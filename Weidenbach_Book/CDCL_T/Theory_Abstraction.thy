theory Theory_Abstraction
  imports Theory_Models
begin

section \<open>Propositional Abstraction and theory lifting\<close>
text 
\<open>
  Instead of doing two similar interpretations on the theory_models locale, I keep the
  "literal stuffing" variant as the baseline and show that an arbitrary theory_models instance,
  together with a function \<open>\<B>2\<T>\<close>, can be lifted to another theory_models instance, such that all
  the correctness theorems can be lifted via \<open>\<B>2\<T>\<close> as well, re-using the concrete atom development.
\<close>

subsection \<open>Renamings\<close>

text \<open>Note: I use \<rho> to denote a general renaming\<close>

definition rename_clause :: \<open>('v \<Rightarrow> 'w) \<Rightarrow> 'v literal list \<Rightarrow> 'w literal list\<close> where
  \<open>rename_clause \<rho> C = map (map_literal \<rho>) C\<close>

definition rename_clauses :: \<open>('v \<Rightarrow> 'w) \<Rightarrow> 'v literal list list \<Rightarrow> 'w literal list list\<close> where
  \<open>rename_clauses \<rho> N = map (rename_clause \<rho>) N\<close>

definition rename_clause_mset :: \<open>('v \<Rightarrow> 'w) \<Rightarrow> 'v clause \<Rightarrow> 'w clause\<close> where
  \<open>rename_clause_mset \<rho> C = (map_literal \<rho>) `# C\<close>

definition rename_clauses_mset :: \<open>('v \<Rightarrow> 'w) \<Rightarrow> 'v clauses \<Rightarrow> 'w clauses\<close> where
  \<open>rename_clauses_mset \<rho> N = (rename_clause_mset \<rho>) `# N\<close>

subsection \<open>Renaming compatibility lemmas\<close>

text \<open>Renaming the computed atoms is the same as computing the renamed atoms\<close>
lemma atm_of_renamed: \<open>\<rho> ` (atm_of ` Ms) = atm_of ` (map_literal \<rho> ` Ms)\<close>
proof
  show \<open>\<rho> ` atm_of ` Ms \<subseteq> atm_of ` map_literal \<rho> ` Ms\<close>
  proof
    fix x
    assume \<open>x \<in> \<rho> ` atm_of ` Ms\<close>
    then show \<open>x \<in> atm_of ` map_literal \<rho> ` Ms\<close>
      by (auto simp: image_image; metis (no_types, lifting) image_iff literal.map_sel(1,2))
  qed
next
  show \<open>atm_of ` map_literal \<rho> ` Ms \<subseteq> \<rho> ` atm_of ` Ms\<close>
  proof
    fix x
    assume \<open>x \<in> atm_of ` map_literal \<rho> ` Ms\<close>
    then show \<open>x \<in> \<rho> ` atm_of ` Ms\<close>
      by (auto simp: image_image; metis image_eqI literal.map_sel(1,2))
  qed
qed
      
text \<open>Renaming the atoms of a clause set is the same as taking the atms of the renamed clauses\<close>
lemma atms_of_mm_renamed: \<open>\<rho> ` atms_of_mm (clss_of N) = atms_of_mm (clss_of (rename_clauses \<rho> N))\<close>
proof
  show \<open>\<rho> ` atms_of_mm (clss_of N) \<subseteq> atms_of_mm (clss_of (rename_clauses \<rho> N))\<close>
  proof
    fix x
    assume \<open>x \<in> \<rho> ` atms_of_mm (clss_of N)\<close> 
    then show \<open>x \<in> atms_of_mm (clss_of (rename_clauses \<rho> N))\<close>
      by (auto simp add: rename_clauses_def rename_clause_def atms_of_ms_def atm_of_def;
          metis atm_of_def atms_of_add_mset image_mset_add_mset insertI1 literal.map_sel(1,2) mset_add set_mset_mset)
  qed
next
  show \<open>atms_of_mm (clss_of (rename_clauses \<rho> N)) \<subseteq> \<rho> ` atms_of_mm (clss_of N)\<close>
  proof
    fix x
    assume \<open>x \<in> atms_of_mm (clss_of (rename_clauses \<rho> N))\<close>
    then show \<open>x \<in> \<rho> ` atms_of_mm (clss_of N)\<close>
      apply (auto simp: rename_clauses_def rename_clause_def image_image atms_of_ms_def atms_of_def atm_of_def)
      subgoal for xa xaa
        by (cases xaa) force+
      done
  qed
qed

lemma atm_of_atms_of_mm_renamed: 
  assumes \<open>atm_of ` set Ms = atms_of_mm (clss_of N)\<close>
  shows \<open>atm_of ` set (map (map_literal \<phi>) Ms) = atms_of_mm (clss_of (rename_clauses \<phi> N))\<close>
proof
  show \<open>atm_of ` set (map (map_literal \<phi>) Ms) \<subseteq> atms_of_mm (clss_of (rename_clauses \<phi> N))\<close>
  proof
    fix x
    assume \<open>x \<in> atm_of ` set (map (map_literal \<phi>) Ms)\<close>
    then show \<open>x \<in> atms_of_mm (clss_of (rename_clauses \<phi> N))\<close>
      using assms by (metis atm_of_renamed atms_of_mm_renamed image_set)
  qed
next
  show \<open>atms_of_mm (clss_of (rename_clauses \<phi> N)) \<subseteq> atm_of ` set (map (map_literal \<phi>) Ms)\<close>
  proof
    fix x
    assume \<open>x \<in> atms_of_mm (clss_of (rename_clauses \<phi> N))\<close>
    then show \<open>x \<in> atm_of ` set (map (map_literal \<phi>) Ms)\<close>
      using assms by (metis atm_of_renamed atms_of_mm_renamed image_set)
  qed
qed

lemma atm_of_sub_atms_of_mm_renamed: 
  assumes \<open>atm_of ` set Ms \<subseteq> atms_of_mm (clss_of N)\<close>
  shows \<open>atm_of ` set (map (map_literal \<phi>) Ms) \<subseteq> atms_of_mm (clss_of (rename_clauses \<phi> N))\<close>
  using assms 
  by (metis (full_types) atm_of_renamed atms_of_mm_renamed image_mono list.set_map) 

subsection \<open>Preservation lemmas\<close>

text \<open>Consistency is preserved under an injective renaming\<close>
lemma consistent_renamed_trail:
  assumes inj: \<open>inj_on \<rho> (atms_of_mm (clss_of N))\<close> and
         atms: \<open>atm_of ` set Ms \<subseteq> atms_of_mm (clss_of N)\<close> and
         cons: \<open>consistent_interp (set Ms)\<close>
  shows \<open>consistent_interp (set (map (map_literal \<rho>) Ms))\<close>
  unfolding consistent_interp_def
proof (rule ccontr)
  assume \<open>\<not> (\<forall>L. \<not> (L \<in> set (map (map_literal \<rho>) Ms) \<and> - L \<in> set (map (map_literal \<rho>) Ms)))\<close>
  then obtain L where L1: \<open>L \<in> set (map (map_literal \<rho>) Ms)\<close> and L2: \<open>- L \<in> set (map (map_literal \<rho>) Ms)\<close>
    by blast
  then obtain a where pos: \<open>Pos a \<in> set (map (map_literal \<rho>) Ms)\<close> and
                      neg: \<open>Neg a \<in> set (map (map_literal \<rho>) Ms)\<close>
    by (metis literal.exhaust uminus_Neg uminus_Pos)
  then obtain b where \<open>\<rho> b = a\<close> and \<open>Pos b \<in> set Ms\<close> and \<open>Neg b \<in> set Ms\<close>
    using inj atms
    using assms(3)
    by (smt (cvc5, interleave) atm_of_eq_atm_of consistent_interp_def image_iff image_set 
          image_subset_iff inj_on_contraD literal.discI(1,2) literal.map_disc_iff 
          literal.map_sel(1,2) literal.sel(1,2) set_mset_mset)
  then show \<open>False\<close>
    using cons by (auto simp: consistent_interp_def)
qed

subsection \<open>Propositional Abstraction\<close>

text 
\<open>
  For abstraction purposes, we introduce an abstraction function similar to the SMT chapter of the
  handbook of satisfiability 2nd edition. This allows us to later on work purely on natural
  numbers, which aligns with how IsaSAT works. Different than in the handbook, I do not ask the
  function to form a bijection. That is we end up with two related functions:
    \<triangleright> \<B>2\<T> translates abstract atoms (e.g. nats) back to our concrete atoms (e.g. arithmetic)
    \<triangleright> \<T>2\<B> translates concrete atoms into abstract ones
  The correctness of the abstraction demands that on some relevant set of concrete atoms \<open>A\<close>
  going from abstract to concrete and back, is the identity function.
\<close>

locale propositional_abstraction =
  fixes A :: \<open>'w set\<close> and 
      \<B>2\<T> :: \<open>'v \<Rightarrow> 'w\<close> and 
      \<T>2\<B> :: \<open>'w \<Rightarrow> 'v\<close>
  assumes id_left: \<open>a \<in> A \<Longrightarrow> \<B>2\<T> (\<T>2\<B> a) = a\<close>
begin

lemma rename_lit_in_A: 
  assumes \<open>atm_of L \<in> A\<close>
  shows \<open>map_literal \<B>2\<T> (map_literal \<T>2\<B> L) = L\<close>
  using assms id_left
  by (metis lit_eq_Neg_Pos_iff(1,2) literal.simps(10,9))

lemma rename_lit_in_N:
  assumes \<open>atms_of_mm (clss_of N) \<subseteq> A\<close> and \<open>atm_of L \<in> atms_of_mm (clss_of N)\<close>
  shows \<open>map_literal \<B>2\<T> (map_literal \<T>2\<B> L) = L\<close>
  using assms id_left rename_lit_in_A by auto

lemma rename_abstract:
  assumes \<open>atms_of_mm (clss_of N) \<subseteq> A\<close>
  shows \<open>(rename_clauses \<B>2\<T> (rename_clauses \<T>2\<B> N)) = N\<close>
  unfolding rename_clauses_def rename_clause_def map_map
proof (rule map_idI)
  fix x
  assume \<open>x \<in> set N\<close>
  then show \<open>(map (map_literal \<B>2\<T>) \<circ> map (map_literal \<T>2\<B>)) x = x\<close>
    using assms apply auto
    using rename_lit_in_A
    by (metis (no_types, lifting) UN_subset_iff atm_of_lit_in_atms_of atms_of_mmltiset 
        atms_of_ms_mset_unfold comp_apply map_idI set_mset_comp_mset subsetD) 
qed

lemma inj_on_abstract:
  assumes \<open>atms_of_mm (clss_of N) \<subseteq> A\<close>
  shows \<open>inj_on \<B>2\<T> (atms_of_mm (clss_of (rename_clauses \<T>2\<B> N)))\<close>
proof
  fix x y
  assume \<open>x \<in> atms_of_mm (clss_of (rename_clauses \<T>2\<B> N))\<close> and 
         \<open>y \<in> atms_of_mm (clss_of (rename_clauses \<T>2\<B> N))\<close> and 
     eq: \<open>\<B>2\<T> x = \<B>2\<T> y\<close>
  then obtain a b where atm_a: \<open>\<T>2\<B> a = x\<close> and \<open>a \<in> atms_of_mm (clss_of N)\<close> and
                        atm_b: \<open>\<T>2\<B> b = y\<close> and \<open>b \<in> atms_of_mm (clss_of N)\<close>
    by (metis (no_types, opaque_lifting) atms_of_mm_renamed image_iff)
  then have \<open>\<B>2\<T> x = a\<close> and 
            \<open>\<B>2\<T> y = b\<close>
    using assms id_left by auto
  then have \<open>a = b\<close> 
    using eq by auto
  then show \<open>x = y\<close> 
    using atm_a atm_b by auto
qed

end

subsection \<open>Lifting\<close>

text 
\<open>
  Here I show how we lift a theory_models instance, by letting the abstracted version
  be a sublocale of it. This gives us access to all relevant theorems, once over the concrete
  and once over the abstract atoms. The main goal here is to show that if a theory solver is
  correct over our concrete atoms, that it will be correct for the abstracted version as well.
  Note that I only impose a \<B>2\<T> function here with no constraints on it, because this construction
  actually works out for any function.
\<close>

locale theory_abstraction = theory_models models holds_atm
  for models :: \<open>'m set\<close> and holds_atm :: \<open>'m \<Rightarrow> 'w \<Rightarrow> bool\<close> +
  fixes \<B>2\<T> :: \<open>'v \<Rightarrow> 'w\<close>
begin

definition abs_holds_atm :: \<open>_\<close> where
  \<open>abs_holds_atm \<sigma> a = holds_atm \<sigma> (\<B>2\<T> a)\<close>

sublocale abs: theory_models
  models
  abs_holds_atm
  .

lemma abs_holds_atm_iff[simp]: \<open>abs_holds_atm \<sigma> a \<longleftrightarrow> holds_atm \<sigma> (\<B>2\<T> a)\<close>
  by (simp add: abs_holds_atm_def)

lemma abs_holds_lit_iff: \<open>abs.holds_lit \<sigma> L \<longleftrightarrow> holds_lit \<sigma> (map_literal \<B>2\<T> L)\<close>
  by (cases L; auto)

lemma abs_holds_lit_set_iff: \<open>(\<forall>L \<in> set Ms. abs.holds_lit \<sigma> L) \<longleftrightarrow> (\<forall>L \<in> set (map (map_literal \<B>2\<T>) Ms). holds_lit \<sigma> L)\<close>
  by (simp add: abs_holds_lit_iff)

lemma abs_holds_lit_clause_iff: \<open>(\<exists>L \<in># C. abs.holds_lit \<sigma> L) \<longleftrightarrow> (\<exists>L \<in># (rename_clause_mset \<B>2\<T> C). holds_lit \<sigma> L)\<close>
  by (simp add: abs_holds_lit_iff rename_clause_mset_def) 

lemma abs_holds_lit_clauses_iff: \<open>(\<forall>C \<in># N. \<exists>L \<in># C. abs.holds_lit \<sigma> L) 
      \<longleftrightarrow> (\<forall>C \<in># (rename_clauses_mset \<B>2\<T> N). \<exists>L \<in># C. holds_lit \<sigma> L)\<close>
  by (simp add: rename_clauses_mset_def abs_holds_lit_clause_iff)

lemma abs_consistency_iff: \<open>(abs.consistency Ms) \<longleftrightarrow> (consistency (map_literal \<B>2\<T> ` Ms))\<close>
  using abs.theory_consistency_def abs_holds_lit_iff theory_consistency_def by auto

lemma abs_entails_iff: \<open>(abs.entails N) \<longleftrightarrow> (entails (rename_clauses_mset \<B>2\<T> N))\<close>
  by (simp add: abs_holds_lit_clauses_iff abs.theory_entails_def theory_entails_def) 

text 
\<open>
  The abstract theory solver needs to link back to the concrete one in the following sense:
    \<triangleright> 
\<close>
theorem abs_\<T>_solver_correct:
  assumes correct: \<open>\<T>_solver_correct \<T>_solver (rename_clauses \<B>2\<T> N)\<close> and
              inj: \<open>inj_on \<B>2\<T> (atms_of_mm (clss_of N))\<close> and
              sub: \<open>\<And>Ms \<eta>. abs_\<T>_solver Ms = Some \<eta> \<Longrightarrow> set \<eta> \<subseteq> set Ms\<close> and
        none_none: \<open>\<And>Ms. abs_\<T>_solver Ms = None \<Longrightarrow> \<T>_solver (map (map_literal \<B>2\<T>) Ms) = None\<close> and
        some_some: \<open>\<And>Ms \<eta>. abs_\<T>_solver Ms = Some \<eta> \<Longrightarrow> \<T>_solver (map (map_literal \<B>2\<T>) Ms) = Some (map (map_literal \<B>2\<T>) \<eta>)\<close>
      shows \<open>abs.\<T>_solver_correct abs_\<T>_solver N\<close>
proof (intro abs.\<T>_solver_correctI)
  show \<open>abs.\<T>_solver_sound abs_\<T>_solver N\<close>
  proof (intro abs.\<T>_solver_soundI)
    fix Ms \<eta>
    assume cons: \<open>consistent_interp (set Ms)\<close> and
           atms: \<open>atm_of ` set Ms \<subseteq> atms_of_mm (clss_of N)\<close> and
           some: \<open>abs_\<T>_solver Ms = Some \<eta>\<close>
  have H1: \<open>consistent_interp (set (map (map_literal \<B>2\<T>) Ms))\<close>
    using consistent_renamed_trail[OF inj] atms cons by auto 
  have H2: \<open>atm_of ` set (map (map_literal \<B>2\<T>) Ms) \<subseteq> atms_of_mm (clss_of (rename_clauses \<B>2\<T> N))\<close>
    using atm_of_sub_atms_of_mm_renamed[OF atms, of \<open>\<B>2\<T>\<close>] by auto
  have H3: \<open>\<T>_solver (map (map_literal \<B>2\<T>) Ms) = Some (map (map_literal \<B>2\<T>) \<eta>)\<close>
    using some_some some by auto
  have incons: \<open>\<not> consistency (set (map (map_literal \<B>2\<T>) \<eta>))\<close> and
         tent: \<open>entails {#mset (remdups (map uminus (map (map_literal \<B>2\<T>) \<eta>)))#}\<close>
    using \<T>_solver_correctD1[OF correct H1 H2 H3] by auto
  have A: \<open>set \<eta> \<subseteq> set Ms\<close> (is \<open>?A\<close>)
    using sub by (simp add: some)
  have B: \<open>\<not> abs.consistency (set \<eta>)\<close> (is \<open>?B\<close>)
    using incons abs_consistency_iff by auto 
  then have C: \<open>abs.entails {#mset (remdups (map uminus \<eta>))#}\<close> (is \<open>?C\<close>)
    using tent abs.theory_inconsistent_negation_valid by auto 
  show \<open>?A \<and> ?B \<and> ?C\<close>
    using A B C by auto
  qed
next
  show \<open>abs.\<T>_solver_complete abs_\<T>_solver N\<close>
  proof(intro abs.\<T>_solver_completeI)
  fix Ms
  assume cons: \<open>consistent_interp (set Ms)\<close> and 
         atms: \<open>atm_of ` set Ms = atms_of_mm (clss_of N)\<close> and 
         none: \<open>abs_\<T>_solver Ms = None\<close>
  have H1: \<open>consistent_interp (set (map (map_literal \<B>2\<T>) Ms))\<close>
    using consistent_renamed_trail[OF inj] atms cons by auto 
  have H2: \<open>atm_of ` set (map (map_literal \<B>2\<T>) Ms) = atms_of_mm (clss_of (rename_clauses \<B>2\<T> N))\<close>
    by (rule atm_of_atms_of_mm_renamed[OF atms, of \<open>\<B>2\<T>\<close>])
  have H3: \<open>\<T>_solver (map (map_literal \<B>2\<T>) Ms) = None\<close> 
    using none_none none by auto
  have \<open>consistency (set (map (map_literal \<B>2\<T>) Ms))\<close>
    by (rule \<T>_solver_correctD2[OF correct H1 H2 H3])
  then obtain \<sigma> where \<open>\<forall>L \<in> (set (map (map_literal \<B>2\<T>) Ms)). holds_lit \<sigma> L\<close> and \<open>\<sigma> \<in> models\<close>
    by (auto simp: theory_consistency_def)
  then show \<open>abs.consistency (set Ms)\<close>
    unfolding abs.theory_consistency_def using abs_holds_lit_set_iff by auto
  qed
qed

end

end