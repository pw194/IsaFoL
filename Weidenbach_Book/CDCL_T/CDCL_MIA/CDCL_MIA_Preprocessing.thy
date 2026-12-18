theory CDCL_MIA_Preprocessing
  imports CDCL_MIA_Interp
begin

section \<open>MIA Preprocessing\<close>
text 
\<open>
  This file contains everything related to preprocessing that is necessary for a MIA top level 
  development. Contrary to the full decision procedure, it uses \<^term>\<open>mixed_cs_solver\<close> and simply 
  solves a list of arithmetic constraints without no booleans. 
  I assume that we obtain a value of the \<^typ>\<open>'b mia_formula\<close> and perform the following 
  pre-processing on it:  
  
    1. Equality removal: The \<^term>\<open>mixed_cs_solver\<close> only operates on the \<^typ>\<open>constraint\<close> type,
       which is defined as follows: 
        
        datatype constraint = LT linear_poly rat
          | GT linear_poly rat
          | LEQ linear_poly rat
          | GEQ linear_poly rat
          | EQ linear_poly rat

       The type does not support disequalities, meaning \<open>p \<noteq> r\<close> where p is a linear polynomial and
       r is a rat. The \<^typ>\<open>'b mia_formula\<close> type allows to create formulas involving negated
       equalities by constructing a \<open>Lit b c\<close> where b is \<^term>\<open>False\<close> and c is a \<^typ>\<open>constraint\<close>
       using the \<^term>\<open>EQ\<close> constructor. Since the atoms are embedded directly into our literals in
       this version, we need to map a (partial) trail to the list of its constraints, to feed that
       resulting constraint list into the \<T>_solver. However, as the solver doesn't understand
       disequalities, which is also apparent by \<^term>\<open>negate_ineq\<close>, I decided to remove them from
       the formula in the very first preprocessing step. This turned out to be effort to
       work with, as everything required proofs about the missing equalities.

    2. Tightening: After the removal of equalities, we tighten the formula. This is done as in
       \<^term>\<open>decide_mia_formula\<close>. It performs \<^term>\<open>tighten_lit\<close> on the literals in the formula,
       leaves the booleans identical and rebuilds conjunctions / disjunctions with the addition
       of potentially simplifying them due to trivial \<^term>\<open>mf_false\<close> and \<^term>\<open>mf_true\<close> that were
       identified. The \<^term>\<open>tighten_lit\<close> definition pushes negation into the constraints, except
       for (dis)equalities, identifies simplifications in (dis)equalities and performs rounding on
       non (dis)equality integral constraints. The parts performed on equalities do not matter here
       as they are already removed in step 1.
                    
    3. CNF conversion: As usual, this is the main input to our SMT decision procedure and the
       conversion is a naive exponential algorithm so far.
\<close>

subsection \<open>Preprocessing\<close>
text \<open>Here the three mentioned steps happen, with a lot of lemmas to reason about missing equalities\<close>

subsubsection \<open>1. Equality removal\<close>
definition split_equality :: \<open>bool \<Rightarrow> linear_poly \<Rightarrow> rat \<Rightarrow> 'b mia_formula\<close> where
  \<open>split_equality b p r = (case b of True \<Rightarrow> Conj [(Lit True (GEQ p r)), (Lit True (LEQ p r))] | 
                                         False \<Rightarrow> Disj [(Lit False (GEQ p r)), (Lit False (LEQ p r))])\<close>

lemma split_equality_simps[simp]:
  \<open>split_equality True p r = Conj [(Lit True (GEQ p r)), (Lit True (LEQ p r))]\<close>
  \<open>split_equality False p r = Disj [(Lit False (GEQ p r)), (Lit False (LEQ p r))]\<close>
  by (auto simp: split_equality_def)

lemma split_equality_correct: \<open>sat_mf_struct v \<beta> (split_equality b p r) \<longleftrightarrow> sat_mf_struct v \<beta> (Lit b (EQ p r))\<close>
  by (cases b; auto)
                            
definition is_EQ_c :: \<open>constraint \<Rightarrow> bool\<close> where
  \<open>is_EQ_c = (\<lambda>c. case c of (EQ p r) \<Rightarrow> True | _ \<Rightarrow> False)\<close>

lemma is_EQ_c_simps[simp]:
  \<open>is_EQ_c (LT p r) = False\<close>
  \<open>is_EQ_c (GT p r) = False\<close>
  \<open>is_EQ_c (LEQ p r) = False\<close>
  \<open>is_EQ_c (GEQ p r) = False\<close>
  \<open>is_EQ_c (EQ p r) = True\<close>
  by (auto simp: is_EQ_c_def)

lemma is_EQ_c_iff_negate_ineq[simp]:
  shows \<open>is_EQ_c (negate_ineq c) \<longleftrightarrow> is_EQ_c c\<close>
  by (cases c; auto)

definition is_EQ_mf :: \<open>'b mia_formula \<Rightarrow> bool\<close> where
  \<open>is_EQ_mf F = (case F of (Lit b c) \<Rightarrow> is_EQ_c c | _ \<Rightarrow> False)\<close>

lemma is_EQ_mf_simps[simp]:
  \<open>is_EQ_mf (Lit b c) = is_EQ_c c\<close>
  \<open>is_EQ_mf (BVar b x) = False\<close>
  \<open>is_EQ_mf (Conj FS) = False\<close>
  \<open>is_EQ_mf (Disj FS) = False\<close>
  by (auto simp: is_EQ_mf_def)

definition is_EQ_atom :: \<open>'b mia_atom \<Rightarrow> bool\<close> where
  \<open>is_EQ_atom = (\<lambda>a. (case a of (ArithAtom (EQ p r)) \<Rightarrow> True | _ \<Rightarrow> False))\<close>

lemma is_EQ_atom_simps[simp]:
  \<open>is_EQ_atom (ArithAtom (LT p r)) = False\<close>
  \<open>is_EQ_atom (ArithAtom (GT p r)) = False\<close>
  \<open>is_EQ_atom (ArithAtom (LEQ p r)) = False\<close>
  \<open>is_EQ_atom (ArithAtom (GEQ p r)) = False\<close>
  \<open>is_EQ_atom (ArithAtom (EQ p r)) = True\<close>
  \<open>is_EQ_atom (BoolAtom b) = False\<close>
  by (auto simp: is_EQ_atom_def)

lemma is_EQ_c_arith_atom[simp]:
  \<open>is_EQ_atom (ArithAtom c) \<longleftrightarrow> is_EQ_c c\<close>
  by (cases c; auto)

definition is_EQ_lit :: \<open>'b mia_atom literal \<Rightarrow> bool\<close> where
  \<open>is_EQ_lit L = is_EQ_atom (atm_of L)\<close>

lemma not_is_EQ_Lit_iff_not_EQ_atom: \<open>\<not> (is_EQ_lit L) \<longleftrightarrow> \<not> (is_EQ_atom (atm_of L))\<close>
  by (auto simp: is_EQ_lit_def is_EQ_atom_def)

definition is_arith_atom :: \<open>'b mia_atom \<Rightarrow> bool\<close> where
  \<open>is_arith_atom = (\<lambda>a. (case a of ArithAtom c \<Rightarrow> True | _ \<Rightarrow> False))\<close>

lemma is_arith_atom_simps[simp]:
  \<open>is_arith_atom (ArithAtom c) = True\<close>
  \<open>is_arith_atom (BoolAtom x) = False\<close>
  by (auto simp: is_arith_atom_def)

definition is_arith_lit :: \<open>'b mia_atom literal \<Rightarrow> bool\<close> where
  \<open>is_arith_lit L = (is_arith_atom (atm_of L))\<close>

lemma is_arith_lit_simps[simp]:
  \<open>is_arith_lit (Pos (ArithAtom a)) = True\<close>
  \<open>is_arith_lit (Neg (ArithAtom a)) = True\<close>
  \<open>is_arith_lit (Pos (BoolAtom a)) = False\<close>
  \<open>is_arith_lit (Neg (BoolAtom a)) = False\<close>
  by (auto simp: is_arith_lit_def)

fun no_EQ :: \<open>'b mia_formula \<Rightarrow> bool\<close> where
  \<open>no_EQ (Lit b c) = (\<not>(is_EQ_c c))\<close> |
  \<open>no_EQ (BVar _ _) = True\<close> |
  \<open>no_EQ (Conj FS) = (\<forall>F \<in> set FS. no_EQ F)\<close> | 
  \<open>no_EQ (Disj FS) = (\<forall>F \<in> set FS. no_EQ F)\<close>

lemma no_EQ_split_equality[simp]: \<open>no_EQ (split_equality b p r)\<close>
  by (cases b; auto)

fun remove_equalities :: \<open>'b mia_formula \<Rightarrow> 'b mia_formula\<close> where
  \<open>remove_equalities (Lit b c)  = (case c of (EQ p r) \<Rightarrow> split_equality b p r | _ \<Rightarrow> (Lit b c))\<close>  |
  \<open>remove_equalities (BVar b x) = (BVar b x)\<close> |
  \<open>remove_equalities (Conj FS)  = Conj (map remove_equalities FS)\<close>  |
  \<open>remove_equalities (Disj FS)  = Disj (map remove_equalities FS)\<close>

lemma no_EQ_remove_equalities: \<open>no_EQ (remove_equalities F)\<close>
  by (induction F; auto split: constraint.splits)

lemma remove_equalities_correct: \<open>sat_mf_struct v \<beta> (remove_equalities F) \<longleftrightarrow> sat_mf_struct v \<beta> F\<close>
  by (induction F; auto split: constraint.splits simp: split_equality_correct)  

lemma negate_ineq_correct: \<open>\<not> (is_EQ_c c) \<Longrightarrow> (v \<Turnstile>\<^sub>c (negate_ineq c)) \<longleftrightarrow> \<not> (v \<Turnstile>\<^sub>c c)\<close>
  by (cases c) auto

lemma negate_ineq_idem[simp]: \<open>negate_ineq (negate_ineq c) = c\<close>
   by (cases c) auto

lemma not_is_EQ_c_iff_lit: \<open>\<not>is_EQ_c c \<longleftrightarrow> no_EQ (Lit b c)\<close>
  by (cases c) auto

lemma is_EQ_c_iff_round_ineq: \<open>is_EQ_c c \<longleftrightarrow> is_EQ_c (round_ineq c)\<close>
  by (cases c) auto

lemma no_EQ_false[simp]: \<open>no_EQ mf_false\<close>
  by (auto simp: mf_false_def)

lemma no_EQ_true[simp]: \<open>no_EQ mf_true\<close>
  by (auto simp: mf_true_def)

lemma no_EQ_tighten_lit: \<open>\<not> is_EQ_c c \<Longrightarrow> no_EQ (tighten_lit I b c)\<close>
  by (cases b; cases c; auto simp: Let_def tighten_lit_def)

subsubsection \<open>2. Tightening\<close>

lemma no_EQ_disj_arg:
  assumes \<open>no_EQ F\<close>
  shows \<open>\<forall>G \<in> set (disj_arg F). no_EQ G\<close>
  using assms by (cases F) auto

lemma no_EQ_conj_arg:
  assumes \<open>no_EQ F\<close>
  shows \<open>\<forall>G \<in> set (conj_arg F). no_EQ G\<close>
  using assms by (cases F) auto

lemma no_EQ_concat_disj:
  assumes \<open>\<forall>F\<in>set FS. no_EQ F\<close>
  shows \<open>\<forall>G \<in> set (concat (map disj_arg FS)). no_EQ G\<close>
  using assms no_EQ_disj_arg by auto

lemma no_EQ_concat_conj:
  assumes \<open>\<forall>F\<in>set FS. no_EQ F\<close>
  shows \<open>\<forall>G \<in> set (concat (map conj_arg FS)). no_EQ G\<close>
  using assms no_EQ_conj_arg by auto

lemma no_EQ_mk_disj:
  assumes \<open>\<forall>F\<in>set FS. no_EQ F\<close>
  shows \<open>no_EQ (mk_disj FS)\<close>
  using assms
  by (metis mk_disj_cases no_EQ.simps(4) no_EQ_concat_disj no_EQ_true) 

lemma no_EQ_mk_conj:
  assumes \<open>\<forall>F\<in>set FS. no_EQ F\<close>
  shows \<open>no_EQ (mk_conj FS)\<close>
  using assms
  by (metis no_EQ_false mk_conj_cases no_EQ.simps(3) no_EQ_concat_conj)

lemma no_EQ_tighten_mf: \<open>no_EQ F \<Longrightarrow> no_EQ (tighten_mf I F)\<close>
  by (induction F; auto simp: no_EQ_mk_conj no_EQ_mk_disj no_EQ_tighten_lit)

subsubsection \<open>3. CNF conversion\<close>
definition cnf_disj :: \<open>'a list list \<Rightarrow> 'a list list \<Rightarrow> 'a list list\<close> where
  \<open>cnf_disj F1 F2 = [C1 @ C2. C1 \<leftarrow> F1, C2 \<leftarrow> F2]\<close>

fun to_cnf :: \<open>'b mia_formula \<Rightarrow> 'b mia_atom literal list list\<close> where
  \<open>to_cnf (Lit b c) = [[lit_of_arith_atom b c]]\<close> |
  \<open>to_cnf (BVar b x) = [[lit_of_bool_atom b x]]\<close> |
  \<open>to_cnf (Conj FS) = concat (map to_cnf FS)\<close> |
  \<open>to_cnf (Disj FS) = foldr cnf_disj (map to_cnf FS) [[]]\<close>

definition holds_cnf :: \<open>(nat \<Rightarrow> real) \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> 'a mia_atom literal list list \<Rightarrow> bool\<close> where
  \<open>holds_cnf v \<beta> Cs = (\<forall>C\<in>set Cs. \<exists>L \<in> set C. holds_lit v \<beta> L)\<close>

lemma cnf_disj_sem: \<open>(holds_cnf v \<beta> (cnf_disj F1 F2)) \<longleftrightarrow> ((holds_cnf v \<beta> F1) \<or> (holds_cnf v \<beta> F2))\<close>
   by (auto simp: holds_cnf_def cnf_disj_def; fastforce)

lemma cnf_foldr: \<open>(holds_cnf v \<beta> (foldr cnf_disj FS [[]])) \<longleftrightarrow> (\<exists>f\<in>set FS. holds_cnf v \<beta> f)\<close>
  using cnf_disj_sem by (induction FS; auto; simp add: holds_cnf_def)

lemma to_cnf_correct: \<open>sat_mf_struct v \<beta> F \<longleftrightarrow> holds_cnf v \<beta> (to_cnf F)\<close>
  by (induction F; auto simp: cnf_foldr; simp add: holds_cnf_def) 

definition cnf :: \<open>'b mia_formula \<Rightarrow> 'b mia_atom clauses\<close> where
  \<open>cnf F = mset (map mset (to_cnf F))\<close>

lemma cnf_correct: \<open>sat_mf_struct v \<beta> F \<longleftrightarrow> (\<forall>C \<in># cnf F. \<exists>L \<in># C. holds_lit v \<beta> L)\<close>
  by (auto simp: cnf_def to_cnf_correct holds_cnf_def)

definition no_EQ_clauses :: \<open>'b mia_atom literal list list \<Rightarrow> bool\<close> where
  \<open>no_EQ_clauses Cs \<longleftrightarrow> (\<forall>C \<in> set Cs. \<forall>L \<in> set C. \<not> is_EQ_lit L)\<close>

lemma no_EQ_clauses_simps[simp]:
  \<open>no_EQ_clauses []\<close>
  \<open>no_EQ_clauses (C # Cs) \<longleftrightarrow> (\<forall>L \<in> set C. \<not> is_EQ_lit L) \<and> no_EQ_clauses Cs\<close>
  \<open>no_EQ_clauses (Cs @ Ds) \<longleftrightarrow> no_EQ_clauses Cs \<and> no_EQ_clauses Ds\<close>
  by (auto simp: no_EQ_clauses_def)

lemma no_EQ_clauses_conat:
  assumes \<open>\<forall>C \<in> set CS. no_EQ_clauses C\<close>
  shows \<open>no_EQ_clauses (concat CS)\<close>
  using assms by (induction CS; auto)

lemma no_EQ_clauses_cnf_disj:
  \<open>no_EQ_clauses A \<Longrightarrow> no_EQ_clauses B \<Longrightarrow> no_EQ_clauses (cnf_disj A B)\<close>
  by (auto simp: no_EQ_clauses_def cnf_disj_def)

lemma no_EQ_clauses_foldr:
  \<open>\<forall>Cs \<in> set CSs. no_EQ_clauses Cs \<Longrightarrow> no_EQ_clauses (foldr cnf_disj CSs [[]])\<close>
  by (induction CSs) (auto simp: no_EQ_clauses_cnf_disj)

lemma to_cnf_no_EQ: \<open>no_EQ F \<Longrightarrow> no_EQ_clauses (to_cnf F)\<close>
   by (induction F; auto simp: no_EQ_clauses_cnf_disj no_EQ_clauses_foldr no_EQ_clauses_conat is_EQ_lit_def) 

lemma to_cnf_remdups_correct: \<open>holds_cnf v \<beta> (map remdups (to_cnf F)) \<longleftrightarrow> holds_cnf v \<beta> (to_cnf F)\<close>
  by (induction F; simp add: holds_cnf_def)

subsubsection \<open>Literals on trail to constraints\<close>

fun constraint_list_of :: \<open>'b mia_atom literal list \<Rightarrow> constraint list\<close> where
  \<open>constraint_list_of [] = []\<close> |
  \<open>constraint_list_of (L#Ms) = (case L of 
      Pos (BoolAtom _) \<Rightarrow> constraint_list_of Ms |
      Neg (BoolAtom _) \<Rightarrow> constraint_list_of Ms |
      Pos (ArithAtom c) \<Rightarrow> c # constraint_list_of Ms |
      Neg (ArithAtom c) \<Rightarrow> negate_ineq c # constraint_list_of Ms)\<close>

lemma no_EQ_constraint_list_of: \<open>(\<forall>L \<in> set Ms. \<not> (is_EQ_lit L)) \<Longrightarrow> \<forall> c \<in> set (constraint_list_of Ms). \<not> (is_EQ_c c)\<close>
    by (induction Ms; auto simp: is_EQ_lit_def split: literal.splits mia_atom.splits)

lemma pos_in_constraint_list: 
  assumes \<open>\<not> is_EQ_lit L\<close> and
          \<open>L = (Pos (ArithAtom c))\<close> and
          \<open>L \<in> set Ms\<close>
        shows \<open>c \<in> set (constraint_list_of Ms)\<close>
  using assms by (induction Ms; auto split: literal.splits mia_atom.splits)

lemma neg_in_constraint_list: 
  assumes \<open>\<not> is_EQ_lit L\<close> and
          \<open>L = (Neg (ArithAtom c))\<close> and
          \<open>L \<in> set Ms\<close>
        shows \<open>negate_ineq c \<in> set (constraint_list_of Ms)\<close>
  using assms by (induction Ms; auto split: literal.splits mia_atom.splits)

lemma lit_in_constraint_list_cs:
  assumes \<open>c \<in> set (constraint_list_of Ms)\<close>
        shows \<open>\<exists>L \<in> set Ms. (L = (Pos (ArithAtom c))) \<or> (L = Neg (ArithAtom (negate_ineq c)))\<close> 
  using assms proof (induction Ms)
  case Nil
  then show ?case by auto
next
  case (Cons a Ms)
  then show ?case by (fastforce split: literal.splits mia_atom.splits)
qed

lemma constraint_list_of_correct: 
  assumes no_EQ: \<open>(\<forall>L \<in> set Ms. \<not> (is_EQ_lit L))\<close>
  shows \<open>(\<forall>c \<in> (set (constraint_list_of Ms)). v \<Turnstile>\<^sub>c c) \<longleftrightarrow> (\<forall>L \<in> set Ms. is_arith_lit L \<longrightarrow> holds_lit v \<beta> L)\<close>
proof
  assume \<open>v \<Turnstile>\<^sub>r\<^sub>c\<^sub>s set (constraint_list_of Ms)\<close>
  then show \<open>\<forall>L\<in>set Ms. is_arith_lit L \<longrightarrow> holds_lit v \<beta> L\<close>
  proof(intro ballI impI)
    fix L
    assume A1: \<open>v \<Turnstile>\<^sub>r\<^sub>c\<^sub>s set (constraint_list_of Ms)\<close> 
        and A2: \<open>L \<in> set Ms\<close> 
        and A3: \<open>is_arith_lit L\<close>
    then show \<open>holds_lit v \<beta> L\<close>
    proof (cases L)
      case (Pos a)
      then show ?thesis
        using A1 A2 A3 assms
        by (metis holds_atm_simps(1) holds_lit_simps(1) is_arith_atom_simps(2) is_arith_lit_def literal.sel(1) mia_atom.exhaust pos_in_constraint_list)
    next
      case (Neg a)
      then show ?thesis
        using A1 A2 A3 assms
        by (metis no_EQ_constraint_list_of holds_atm_simps(1) holds_lit_simps(2) is_arith_atom_simps(2) is_arith_lit_def literal.sel(2) mia_atom.exhaust neg_in_constraint_list negate_ineq_correct negate_ineq_idem)
    qed
  qed
next
  assume B1: \<open>\<forall>L\<in>set Ms. is_arith_lit L \<longrightarrow> holds_lit v \<beta> L\<close>
  then show \<open>v \<Turnstile>\<^sub>r\<^sub>c\<^sub>s set (constraint_list_of Ms)\<close>
  proof (intro ballI)
    fix c
    assume B2: \<open>c \<in> set (constraint_list_of Ms)\<close>
    then show \<open>v \<Turnstile>\<^sub>c c\<close> using B1
      using assms no_EQ_constraint_list_of lit_in_constraint_list_cs negate_ineq_correct by fastforce
  qed
qed

lemma constraint_list_of_filter_arith: 
  \<open>constraint_list_of (filter is_arith_lit Ms) = constraint_list_of Ms\<close>
    by (induction Ms) (auto simp: is_arith_lit_def split: literal.splits mia_atom.splits)

subsubsection \<open>Combined preprocessing\<close>

definition preprocess_formula :: \<open>var set \<Rightarrow> 'b mia_formula \<Rightarrow> 'b mia_atom literal list list\<close> where
  \<open>preprocess_formula I F = to_cnf (tighten_mf I (remove_equalities F))\<close>

lemma no_EQ_preprocess_formula: 
  assumes \<open>C \<in> set (preprocess_formula I F)\<close> and
          \<open>L \<in> set C\<close>
    shows \<open>\<not> (is_EQ_lit L)\<close>
   using assms to_cnf_no_EQ[OF no_EQ_tighten_mf[OF no_EQ_remove_equalities]]
   by (metis no_EQ_clauses_def preprocess_formula_def) 

lemma no_EQ_preprocess_formula_atom: 
  assumes \<open>a \<in> atms_of_mm (mset (map mset (preprocess_formula (int_vars_set Is) F)))\<close> 
  shows \<open>\<not>(is_EQ_atom a)\<close>
  using assms no_EQ_preprocess_formula
  by (fastforce simp: atms_of_ms_def atms_of_def is_EQ_lit_def)

lemma no_EQ_preprocess_trail:
  assumes \<open>atm_of ` set Ms \<subseteq> atms_of_mm (clss_of (preprocess_formula (int_vars_set II) F))\<close>
  shows \<open>\<forall>L \<in> set Ms. \<not> is_EQ_lit L\<close>
  using assms
  by (meson image_subset_iff is_EQ_lit_def no_EQ_preprocess_formula_atom)

lemma preprocess_formula_correct: \<open>wf_integral v I \<Longrightarrow> sat_mf_struct v \<beta> F \<longleftrightarrow> holds_cnf v \<beta> (preprocess_formula I F)\<close>
  by (metis preprocess_formula_def remove_equalities_correct sat_tighten_mf to_cnf_correct)

subsection \<open>The \<T>_solver\<close>

definition bool_val :: \<open>var mia_atom literal list \<Rightarrow> (var \<Rightarrow> bool)\<close> where
  \<open>bool_val Ms b \<longleftrightarrow> Pos (BoolAtom b) \<in> set Ms\<close>

definition mia_\<T>_solver :: \<open>'c :: lira_solver_config \<Rightarrow> int_vars \<Rightarrow> var mia_atom literal list \<Rightarrow>
    ((nat \<Rightarrow> rat) \<times> (var \<Rightarrow> bool)) option\<close> where
  \<open>mia_\<T>_solver c Is Ms = map_option (\<lambda>v. (v, bool_val Ms)) (mixed_cs_solver c (constraint_list_of Ms) Is)\<close>

definition mia_\<T>_solver\<^sub>C :: \<open>'c :: lira_solver_config \<Rightarrow> int_vars \<Rightarrow> var mia_atom literal list \<Rightarrow> var mia_atom literal list option\<close> where
  \<open>mia_\<T>_solver\<^sub>C c Is Ms = (if Option.is_none (mia_\<T>_solver c Is Ms) then Some (filter is_arith_lit Ms) else None)\<close>

lemma holds_bool_lit_from_list:
  assumes \<open>consistent_interp (set Ms)\<close> and 
          \<open>L \<in> set Ms\<close> and 
          \<open>\<not> is_arith_lit L\<close>
  shows \<open>holds_lit v (bool_val Ms) L\<close>
  using assms
  by (cases L) (auto simp: bool_val_def consistent_interp_def is_arith_lit_def is_arith_atom_def 
                split: mia_atom.splits)

lemma mia_\<T>_solver_sound:
  assumes some: \<open>mia_\<T>_solver c II Ms = Some (v, \<beta>)\<close> and
          cons: \<open>consistent_interp (set Ms)\<close> and
         no_EQ: \<open>\<forall>L \<in> set Ms. \<not> is_EQ_lit L\<close>
        shows \<open>wf_integral (of_rat_val v) (int_vars_set II)\<close> and
              \<open>\<forall>L \<in> set Ms. holds_lit (of_rat_val v) \<beta> L\<close>
proof -
  have \<open>(mixed_cs_solver c (constraint_list_of Ms) II) = Some v\<close> and 
   bv: \<open>\<beta> = bool_val Ms\<close>
    using some by (auto simp: mia_\<T>_solver_def)
  then have rmcs: \<open>of_rat_val v \<Turnstile>\<^sub>r\<^sub>m\<^sub>c\<^sub>s (set (constraint_list_of Ms), int_vars_set II)\<close>
    using mixed_cs_solver_sat(2)[of c \<open>(constraint_list_of Ms)\<close> II v] by auto
  then show \<open>wf_integral (of_rat_val v) (int_vars_set II)\<close>
    by auto
  have arith: \<open>\<forall>L \<in> set Ms. is_arith_lit L \<longrightarrow> holds_lit (of_rat_val v) \<beta> L\<close> for \<beta>
    using constraint_list_of_correct[OF no_EQ] rmcs by auto
  show \<open>\<forall>L \<in> set Ms. holds_lit (of_rat_val v) \<beta> L\<close>
    using arith holds_bool_lit_from_list[OF cons] bv by auto
qed

lemma mia_\<T>_solver_complete:
  assumes none: \<open>mia_\<T>_solver c II Ms = None\<close> and 
         no_EQ: \<open>\<forall>L \<in> set Ms. \<not> is_EQ_lit L\<close>
  shows \<open>\<not> theory_consistency_mia (set Ms) (int_vars_set II)\<close>
proof
  have none': \<open>mixed_cs_solver c (constraint_list_of Ms) II = None\<close>
    using none by (simp add: mia_\<T>_solver_def) 
  assume \<open>theory_consistency_mia (set Ms) (int_vars_set II)\<close>
  then obtain w \<beta> where integral: \<open>wf_integral w (int_vars_set II)\<close> and
                        holds: \<open>\<forall>L \<in> set Ms. holds_lit w \<beta> L\<close>
    by (auto simp: theory_consistency_mia_def)
  have \<open>w \<Turnstile>\<^sub>r\<^sub>m\<^sub>c\<^sub>s (set (constraint_list_of Ms), int_vars_set II)\<close>
    using constraint_list_of_correct[OF no_EQ] holds integral by auto
  then show False
     using mixed_cs_solver_unsat(2)[OF none'] by auto
qed

lemma mia_solver_correct: \<open>theory_context.\<T>_solver_correct theory_entails_clauses_mia theory_consistency_mia 
  (int_vars_set II) (mia_\<T>_solver\<^sub>C c II) (preprocess_formula (int_vars_set II) F)\<close>
proof (intro theory_context.\<T>_solver_correctI[OF theory_context_mia])
  fix Ms
  assume cons: \<open>consistent_interp (set Ms)\<close> and 
         atms: \<open>atm_of ` set Ms = atms_of_mm (clss_of (preprocess_formula (int_vars_set II) F))\<close> and
         none: \<open>mia_\<T>_solver\<^sub>C c II Ms = None\<close>
  then obtain v \<beta> where some: \<open>mia_\<T>_solver c II Ms = Some (v, \<beta>)\<close>
    using none unfolding mia_\<T>_solver\<^sub>C_def
    by (metis is_none_code(1) option.distinct(1) option.exhaust prod.exhaust) 
  then have integral: \<open>wf_integral (of_rat_val v) (int_vars_set II)\<close> and
            all: \<open>\<forall>L \<in> set Ms. holds_lit (of_rat_val v) \<beta> L\<close>
    using mia_\<T>_solver_sound[OF some cons] no_EQ_preprocess_trail[of Ms II F] 
          atms by auto
  show \<open>theory_consistency_mia (set Ms) (int_vars_set II)\<close>
    using integral all theory_consistency_mia_def[of \<open>set Ms\<close> \<open>int_vars_set II\<close>] by auto 
next
  fix Ms \<eta>
  assume cons: \<open>consistent_interp (set Ms)\<close> and
         atms: \<open>atm_of ` set Ms \<subseteq> atms_of_mm (clss_of (preprocess_formula (int_vars_set II) F))\<close> and
         some\<^sub>C: \<open>mia_\<T>_solver\<^sub>C c II Ms = Some \<eta>\<close>
  then have none: \<open>mia_\<T>_solver c II Ms = None\<close>
    by (metis Option.is_none_def mia_\<T>_solver\<^sub>C_def option.simps(3)) 
  then have none': \<open>mia_\<T>_solver c II \<eta> = None\<close>
    apply (simp add: mia_\<T>_solver_def constraint_list_of_filter_arith)
    using some\<^sub>C by (metis constraint_list_of_filter_arith mia_\<T>_solver\<^sub>C_def option.discI option.simps(1)) 
  then have sub: \<open>set \<eta> \<subseteq> set Ms\<close> (is \<open>?A\<close>)
    using none some\<^sub>C unfolding mia_\<T>_solver\<^sub>C_def by auto 
  have inc: \<open>\<not> theory_consistency_mia (set \<eta>) (int_vars_set II)\<close> (is \<open>?B\<close>)
    using mia_\<T>_solver_complete[OF none'] no_EQ_preprocess_trail[of Ms II F]
          atms some\<^sub>C constraint_list_of_filter_arith[of \<eta>] sub by auto 
  have tent: \<open>theory_entails_clauses_mia (int_vars_set II) {#mset (remdups (map uminus \<eta>))#}\<close> (is \<open>?C\<close>)
    using theory_inconsistent_negation_valid[OF inc] by auto 
  show \<open>?A \<and> ?B \<and> ?C\<close>
    using sub inc tent by auto
qed

(*Tseitin experiment*)
(*
definition emit_conj :: \<open>nat mia_atom literal \<Rightarrow> nat mia_atom literal list \<Rightarrow> (nat mia_atom literal list list)\<close> where
  \<open>emit_conj L Ls = (L # (map uminus Ls)) # [[L', -L]. L' \<leftarrow> Ls]\<close>

definition emit_disj :: \<open>nat mia_atom literal \<Rightarrow> nat mia_atom literal list \<Rightarrow> (nat mia_atom literal list list)\<close> where
  \<open>emit_disj L Ls = (-L # Ls) # [[-L', L]. L' \<leftarrow> Ls]\<close>

fun tseitin :: \<open>nat \<Rightarrow> nat mia_formula \<Rightarrow> (nat mia_atom literal list list) \<Rightarrow> nat \<times> (nat mia_atom literal) \<times> (nat mia_atom literal list list)\<close> and 
     tseitin_list :: \<open>nat \<Rightarrow> nat mia_formula list \<Rightarrow> (nat mia_atom literal list) \<Rightarrow> (nat mia_atom literal list list) \<Rightarrow> nat \<times> (nat mia_atom literal list) \<times> (nat mia_atom literal list list)\<close>
where
  \<open>tseitin n (Lit b c) acc = (n, lit_of_arith_atom b c, acc)\<close> |
  \<open>tseitin n (BVar b x) acc = (n, lit_of_bool_atom b x, acc)\<close> |
  \<open>tseitin n (Conj FS) acc = (let (m, lits, acc') = tseitin_list n FS [] acc; fresh = Pos (BoolAtom m) in (m+1, fresh, (emit_conj fresh lits)@acc'))\<close> |
  \<open>tseitin n (Disj FS) acc = (let (m, lits, acc') = tseitin_list n FS [] acc; fresh = Pos (BoolAtom m) in (m+1, fresh, (emit_disj fresh lits)@acc'))\<close> |

  \<open>tseitin_list n [] Ls acc = (n, Ls, acc)\<close> | 
  \<open>tseitin_list n (F#Fs) Ls acc = (let (m, lit, acc') = tseitin n F acc in tseitin_list m Fs (lit#Ls) acc')\<close>

(*
lemma decide_mia_formula_main_sat:
  "decide_mia_formula_main c Is bm cm ks fs = Some (w, \<beta>) \<Longrightarrow> cm_inv (int_vars_set Is) cm ks \<Longrightarrow> \<forall> f \<in> set fs. wf_kf (int_vars_set Is) f \<Longrightarrow>
    of_rat_val w \<Turnstile>\<^sub>r\<^sub>m\<^sub>c\<^sub>s ({}, int_vars_set Is) \<and> sat_bm \<beta> bm \<and> sat_cm (of_rat_val w) cm \<and>
    (\<forall> f \<in> set fs. sat_kf (of_rat_val w) \<beta> f)"
  "decide_mia_formula_disj c Is bm cm ks gs fs = Some (w, \<beta>) \<Longrightarrow> cm_inv (int_vars_set Is) cm ks \<Longrightarrow> \<forall> f \<in> set (gs @ fs). wf_kf (int_vars_set Is) f \<Longrightarrow>
    of_rat_val w \<Turnstile>\<^sub>r\<^sub>m\<^sub>c\<^sub>s ({}, int_vars_set Is) \<and> sat_bm \<beta> bm \<and> sat_cm (of_rat_val w) cm \<and>
    (\<exists> g \<in> set gs. sat_kf (of_rat_val w) \<beta> g) \<and> (\<forall> f \<in> set fs. sat_kf (of_rat_val w) \<beta> f)"
proof (induct c Is bm cm ks fs and c Is bm cm ks gs fs rule: decide_mia_formula_main_decide_mia_formula_disj.induct)
*)

lemma tseitin_counter_mono:
  \<open>tseitin n F acc = (m, L, acc') \<Longrightarrow> n \<le> m\<close>
  \<open>tseitin_list n Fs Ls acc = (m, Ls', acc') \<Longrightarrow> n \<le> m\<close>
proof(induction n F acc and n Fs Ls acc arbitrary: m L acc' and m Ls' acc' rule: tseitin_tseitin_list.induct)
  oops
  

fun tseitin_conj where
  \<open>tseitin_conj n [] acc = acc\<close> |
  \<open>tseitin_conj n (F#Fs) acc = (let (m, lit, acc') = tseitin n F acc in tseitin_conj m Fs ([lit]#acc'))\<close>

definition tseitin_to_cnf  where
  \<open>tseitin_to_cnf n F = (case F of
       Conj FS \<Rightarrow> tseitin_conj n FS []
     | Disj FS \<Rightarrow> (let (_, Ls, acc) = tseitin_list n FS [] [] in Ls # acc)
     | _ \<Rightarrow> (let (_, L, acc) = tseitin n F [] in [L] # acc))\<close>

definition F_test :: \<open>nat mia_formula\<close> where
  \<open>F_test = Conj [BVar True 0, Disj [BVar True 1, Conj [BVar True 2, BVar True 3]]]\<close>

value \<open>tseitin_to_cnf 4 F_test\<close>
*)
end