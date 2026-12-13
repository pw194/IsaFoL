theory CDCL_MIA_Implementation_New
  imports CDCL_MIA_Interp CDCL_T.CDCL_T_Implementation
begin

interpretation cdcl_mia: cdcl\<^sub>\<T>_impl theory_entails_clauses_mia theory_check_mia \<open>set Is\<close> for Is
  apply unfold_locales
  apply (simp add: theory_mia.theory_model_sound)
  apply (meson theory_mia.theory_model_found_or_conflict)
  by (simp add: theory_mia.theory_extendable)

subsection \<open>CNF conversion\<close>
text \<open>For the CNF we simply multiply out / distribute, which leads to an exponential blowup\<close>
definition cnf_disj :: \<open>'a list list \<Rightarrow> 'a list list \<Rightarrow> 'a list list\<close> where
  \<open>cnf_disj F1 F2 = [C1 @ C2. C1 \<leftarrow> F1, C2 \<leftarrow> F2]\<close>

fun to_cnf :: \<open>'b mia_formula \<Rightarrow> 'b mia_atom literal list list\<close> where
  \<open>to_cnf (Lit b c) = [[lit_of_arith_atom b c]]\<close> |
  \<open>to_cnf (BVar b x) = [[lit_of_bool_atom b x]]\<close> |
  \<open>to_cnf (Conj FS) = concat (map to_cnf FS)\<close> |
  \<open>to_cnf (Disj FS) = foldr cnf_disj (map to_cnf FS) [[]]\<close>

definition holds_cnf :: \<open>(nat \<Rightarrow> real) \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> 'a mia_atom literal list list \<Rightarrow> bool\<close> where
  \<open>holds_cnf v \<beta> CS = (\<forall>C\<in>set CS. \<exists>L \<in> set C. holds_lit v \<beta> L)\<close>

lemma cnf_disj_sem: \<open>(holds_cnf v \<beta> (cnf_disj F1 F2)) \<longleftrightarrow> ((holds_cnf v \<beta> F1) \<or> (holds_cnf v \<beta> F2))\<close>
   by (auto simp: holds_cnf_def cnf_disj_def; fastforce)

lemma cnf_foldr: \<open>(holds_cnf v \<beta> (foldr cnf_disj FS [[]])) \<longleftrightarrow> (\<exists>F\<in>set FS. holds_cnf v \<beta> F)\<close>
proof (induction FS)
  case Nil
  then show ?case by (auto simp: holds_cnf_def)
next
  case (Cons a FS)
  then show ?case by (auto simp: cnf_disj_sem)
qed

lemma to_cnf_correct: \<open>sat_mf_struct v \<beta> F \<longleftrightarrow> holds_cnf v \<beta> (to_cnf F)\<close>
proof (induction F)
  case (Conj x)
  then show ?case unfolding holds_cnf_def by auto
next
  case (Disj x)
  then show ?case by (auto simp: cnf_foldr)
next
  case (Lit x1a x2a)
  then show ?case 
    unfolding holds_cnf_def using literal.inject(2) by fastforce
next
  case (BVar x1a x2a)
  then show ?case unfolding holds_cnf_def using literal.inject(2) by fastforce
qed

lemma to_cnf_remdups_correct: \<open>holds_cnf v \<beta> (map remdups (to_cnf F)) \<longleftrightarrow> holds_cnf v \<beta> (to_cnf F)\<close>
proof (induction F)
  case (Conj x)
  then show ?case by (simp add: holds_cnf_def)
next
  case (Disj x)
  then show ?case by (simp add: holds_cnf_def)
next
  case (Lit x1a x2a)
  then show ?case by auto
next
  case (BVar x1a x2a)
  then show ?case by auto
qed

definition cnf :: \<open>'b mia_formula \<Rightarrow> 'b mia_atom clauses\<close> where
  \<open>cnf F = mset (map mset (to_cnf F))\<close>

lemma cnf_correct: \<open>sat_mf_struct v \<beta> F \<longleftrightarrow> (\<forall>C \<in># cnf F. \<exists>L \<in># C. holds_lit v \<beta> L)\<close>
  by (auto simp: cnf_def to_cnf_correct holds_cnf_def)

lemma sat_conj: \<open>sat_mf_struct v \<beta> (Conj (map lit_to_mf Ms)) \<longleftrightarrow> (\<forall>L \<in> set Ms. holds_lit v \<beta> L)\<close>
proof (induction Ms)
  case Nil
  then show ?case by auto
next
  case (Cons a Ms)
  then show ?case
    by (simp add: lit_to_mf_correct) 
qed

definition mia_\<T>_solver :: \<open>'c :: lira_solver_config \<Rightarrow> var list \<Rightarrow> var mia_atom literal list \<Rightarrow> ((nat \<Rightarrow> rat) \<times> (nat \<Rightarrow> bool)) option\<close> where
  \<open>mia_\<T>_solver c Is = (\<lambda>Ms. decide_mia_formula c Is (Conj (map lit_to_mf Ms)))\<close>

definition mia_\<T>_solver\<^sub>C :: \<open>'c :: lira_solver_config \<Rightarrow> var list \<Rightarrow> var mia_atom literal list \<Rightarrow> var mia_atom literal list option\<close> where
  \<open>mia_\<T>_solver\<^sub>C c Is Ms = (if Option.is_none (mia_\<T>_solver c Is Ms) then Some Ms else None)\<close>

lemma mia_solver_iff:
  \<open>(\<not> Option.is_none (mia_\<T>_solver c Is Ms)) \<longleftrightarrow> theory_check_mia (set Ms) (set Is)\<close>
proof
  assume \<open>\<not> Option.is_none (mia_\<T>_solver c Is Ms)\<close>
  then obtain v \<beta> where sat: \<open>sat_mf v Is \<beta> (Conj (map lit_to_mf Ms))\<close>
    using decide_mia_formula_sat unfolding mia_\<T>_solver_def
    by (metis is_none_code(1) option.exhaust surj_pair)  
  show \<open>theory_check_mia (set Ms) (set Is)\<close>
    unfolding theory_check_mia_def 
  proof (intro exI[of _ v] exI[of _ \<beta>] conjI)
    show \<open>wf_integral v (set Is)\<close>
      using sat unfolding sat_mf_def by auto 
  next
    show \<open>Ball (set Ms) (holds_lit v \<beta>)\<close>
      using sat unfolding sat_mf_def using sat_conj by blast 
  qed
next
  assume A1: \<open>theory_check_mia (set Ms) (set Is)\<close>
  then obtain v \<beta> where integral: \<open>wf_integral v (set Is)\<close> \<open>Ball (set Ms) (holds_lit v \<beta>)\<close>
    by (auto simp: theory_check_mia_def)
  then have con: \<open>sat_mf_struct v \<beta> (Conj (map lit_to_mf Ms))\<close>
    using sat_conj by blast 
  show \<open>\<not> Option.is_none (mia_\<T>_solver c Is Ms)\<close>
  proof
    assume \<open>Option.is_none (mia_\<T>_solver c Is Ms)\<close>
    then have \<open>\<nexists>v \<beta>. sat_mf v Is \<beta> (Conj (map lit_to_mf Ms))\<close>
      unfolding mia_\<T>_solver_def using decide_mia_formula_unsat by (metis Option.is_none_def) 
    then show \<open>False\<close>
      using integral con unfolding sat_mf_def
      by (meson empty_iff satisfies_real_mixed_constraints.simps) 
  qed
qed

corollary mia_solver_correct: \<open>cdcl_mia.\<T>_solver_correct Is (mia_\<T>_solver\<^sub>C c Is) N\<close>
proof (intro cdcl_mia.\<T>_solver_correctI)
  fix Ms
  assume cons: \<open>consistent_interp (set Ms)\<close> and
         atms: \<open>atm_of ` set Ms \<subseteq> atms_of_mm (mset (map mset N))\<close> and
         none: \<open>mia_\<T>_solver\<^sub>C c Is Ms = None\<close>
  then show \<open>theory_check_mia (set Ms) (set Is)\<close>
    using mia_solver_iff by (metis mia_\<T>_solver\<^sub>C_def option.discI) 
next
  fix Ms \<eta>
  assume cons: \<open>consistent_interp (set Ms)\<close> and
         atms: \<open>atm_of ` set Ms \<subseteq> atms_of_mm (mset (map mset N))\<close> and
         some: \<open>mia_\<T>_solver\<^sub>C c Is Ms = Some \<eta>\<close>
  have A: \<open>set \<eta> \<subseteq> set Ms\<close> (is ?A)
    using some by (auto simp: mia_\<T>_solver\<^sub>C_def split: if_splits)
  moreover have B: \<open>\<not> theory_check_mia (set \<eta>) (set Is)\<close> (is ?B)
    using some by (metis mia_\<T>_solver\<^sub>C_def mia_solver_iff option.discI option.inject)
  moreover have C: \<open>theory_entails_clauses_mia (set Is) {#mset (remdups (map uminus \<eta>))#}\<close> (is ?C)
    using theory_inconsistent_negation_valid
    using B by fastforce 
  ultimately show \<open>?A \<and> ?B \<and> ?C\<close>
    by auto
qed

(*Compared to dpll we can use the conflict component to do the SAT / UNSAT check!*)
definition cdcl_mia :: \<open>'c :: lira_solver_config \<Rightarrow> var list \<Rightarrow> var mia_formula \<Rightarrow> ((nat \<Rightarrow> rat) \<times> (nat \<Rightarrow> bool)) option\<close> where
  \<open>cdcl_mia c Is F = (let N = map remdups (to_cnf F);
                          (M, _, _, E) = cdcl\<^sub>\<T>_partial (mia_\<T>_solver\<^sub>C c Is) ([], N, [], None);
                          Ms = map lit_of M
                       in case E of None \<Rightarrow> mia_\<T>_solver c Is Ms | Some _ \<Rightarrow> None)\<close>
(*
definition dpll_mia :: \<open>'c :: lira_solver_config \<Rightarrow> var list \<Rightarrow> var mia_formula \<Rightarrow> ((nat \<Rightarrow> rat) \<times> (nat \<Rightarrow> bool)) option\<close> where
  \<open>dpll_mia c Is F = (let N = to_cnf F;
      (M, _) = DPLL_T_partial (\<lambda>Ms. \<not> Option.is_none (mia_\<T>_solver c Is Ms)) ([], N);
      Ms = map lit_of M
    in if \<forall>C \<in> set N. \<exists>L \<in> set C. L \<in> set Ms then mia_\<T>_solver c Is Ms else None)\<close>
*)

theorem dpll_mia_formula_sat: 
  assumes "cdcl_mia c Is F = Some (v, \<beta>)"
  shows "sat_mf (of_rat_val v) Is \<beta> F"
proof -
  define N where \<open>N = map remdups (to_cnf F)\<close>
  obtain M N' U E where run: \<open>cdcl\<^sub>\<T>_partial (mia_\<T>_solver\<^sub>C c Is) ([], N, [], None) = (M, N', U, E)\<close>
    using assms N_def unfolding cdcl_mia_def by (metis (lifting) prod.exhaust)
  define Ms where \<open>Ms = map lit_of M\<close>
  have no_conf: \<open>E = None\<close> 
  and vals: \<open>mia_\<T>_solver c Is Ms = Some (v, \<beta>)\<close>
    using assms run
    unfolding cdcl_mia_def N_def Ms_def
    by (auto simp: Let_def split: if_splits option.splits)
  then have some_vals: \<open>decide_mia_formula c Is (Conj (map lit_to_mf Ms)) = Some (v, \<beta>)\<close>
    by (simp add: mia_\<T>_solver_def) \<comment> \<open>Our \<T>_solver gave the valuations\<close>
  then have satconjmf: \<open>sat_mf (of_rat_val v) Is \<beta> (Conj (map lit_to_mf Ms))\<close>
    by (rule decide_mia_formula_sat) \<comment> \<open>Using René's theorem\<close>
  then have satconj: \<open>sat_mf_struct (of_rat_val v) \<beta> (Conj (map lit_to_mf Ms))\<close>
    by (auto simp: sat_mf_def) \<comment> \<open>By definition\<close>
  then have all: \<open>(\<forall>L \<in> set Ms. holds_lit (of_rat_val v) \<beta> L)\<close>
    using sat_conj by blast
  have dis: \<open>\<forall>C\<in>set N. distinct C\<close>
    using N_def by auto
  have solver: \<open>cdcl_mia.\<T>_solver_correct Is (mia_\<T>_solver\<^sub>C c Is) N\<close>
    using mia_solver_correct by auto
  have \<open>conflicting (toS (M, N', U, E)) = None\<close>
    using raw_conflicting_conv raw_conflicting_noTrue_iff_toS no_conf by blast 
  then have asm: \<open>trail (toS (M, N', U, E)) \<Turnstile>asm mset `# mset N\<close>
       \<open>theory_check_mia (lits_of_l (trail (toS (M, N', U, E)))) (set Is)\<close>
       \<open>cdcl_mia.satisfiable\<^sub>\<T> Is (set_mset (mset `# mset N))\<close>
    using cdcl_mia.cdcl\<^sub>\<T>_partial_correct[OF run dis solver] by auto
  have \<open>lits_of_l (trail (toS (M, N', U, E))) = set Ms\<close>
    by (simp add: Ms_def lits_of_def cdcl\<^sub>W_restart_mset_state image_image)
  then have sat: \<open>\<forall>C \<in> set N. \<exists>L \<in> set C. L \<in> set Ms\<close>
    using asm by (auto simp: true_annots_true_cls true_clss_def true_cls_def)
  show \<open>sat_mf (of_rat_val v) Is \<beta> F\<close>
    unfolding sat_mf_def
    using N_def all sat satconjmf to_cnf_remdups_correct[of \<open>of_rat_val v\<close> \<beta> F]
    by (meson holds_cnf_def sat_mf_def to_cnf_correct) 
qed

lemma todo: \<open>cdcl_mia.satisfiable\<^sub>\<T> Is N \<longleftrightarrow> theory_mia.satisfiable\<^sub>\<T> (set Is) N\<close>
  by (simp add: cdcl_mia.satisfiable\<^sub>\<T>_def theory_mia.satisfiable\<^sub>\<T>_def)

theorem decide_mia_formula_unsat: 
  assumes "cdcl_mia c Is F = None"
  shows "\<nexists> v \<beta>. sat_mf v Is \<beta> F"
proof 
  define N where \<open>N = map remdups (to_cnf F)\<close>
  obtain M N' U E where run: \<open>cdcl\<^sub>\<T>_partial (mia_\<T>_solver\<^sub>C c Is) ([], N, [], None) = (M, N', U, E)\<close>
    using assms N_def[symmetric] unfolding cdcl_mia_def by (metis (lifting) prod.exhaust)
  define Ms where \<open>Ms = map lit_of M\<close>
  assume \<open>\<exists>v \<beta>. sat_mf v Is \<beta> F\<close>
  then obtain v \<beta> where sat: \<open>sat_mf v Is \<beta> F\<close> by auto
  then have clauses: \<open>holds_cnf v \<beta> N\<close>
    unfolding sat_mf_def N_def to_cnf_remdups_correct[of v \<beta> F] using to_cnf_correct by auto
  have integral: \<open>wf_integral v (set Is)\<close>
    using sat by (auto simp: sat_mf_def)
  have dist: \<open>\<forall>C \<in> set N. distinct C\<close> by (simp add: N_def)
  have solver: \<open>cdcl_mia.\<T>_solver_correct Is (mia_\<T>_solver\<^sub>C c Is) N\<close>
    using mia_solver_correct by auto
  have models: \<open>\<forall>C \<in># mset `# mset N. \<exists>L \<in># C. holds_lit v \<beta> L\<close>
    using clauses by (auto simp: holds_cnf_def)
  then have \<open>theory_mia.satisfiable\<^sub>\<T> (set Is) (set_mset (mset `# mset N))\<close>
    using satisfiable\<^sub>\<T>_iff_model integral by blast 
  then have sat_t: \<open>cdcl_mia.satisfiable\<^sub>\<T> Is (set_mset (mset `# mset N))\<close>
    by (simp add: todo)
  show \<open>False\<close> proof(cases \<open>E \<noteq> None\<close>)
    case True
    then have \<open>conflicting (toS (M, N', U, E)) \<noteq> None\<close>
      using raw_conflicting_conv raw_conflicting_noTrue_iff_toS by blast 
    then show ?thesis 
      using sat_t cdcl_mia.cdcl\<^sub>\<T>_partial_correct[OF run dist solver] by auto
  next
    case False
    then have none: \<open>mia_\<T>_solver c Is Ms = None\<close>
      using run assms N_def Ms_def unfolding cdcl_mia_def 
      by (auto simp: Let_def split: if_splits option.splits)
    have \<open>E = None\<close> using False by auto 
    then have \<open>conflicting (toS (M, N', U, E)) = None\<close> 
      using raw_conflicting_conv raw_conflicting_noTrue_iff_toS by blast
    then have H: \<open>theory_check_mia (lits_of_l (trail (toS (M, N', U, E)))) (set Is)\<close>
      using cdcl_mia.cdcl\<^sub>\<T>_partial_correct[OF run dist solver] by auto
    have \<open>lits_of_l (trail (toS (M, N', U, E))) = set Ms\<close>
      by (simp add: Ms_def lits_of_def cdcl\<^sub>W_restart_mset_state image_image)
    then show ?thesis using none H mia_solver_iff[of c Is Ms] Ms_def sat_t
      by (metis Option.is_none_def) 
  qed
qed

subsection \<open>Code gen test\<close>
(*Code gen test*)
derive (eq) ceq literal
derive (no) ccompare literal
derive (dlist) set_impl literal

derive (eq) ceq mia_atom
derive (no) ccompare mia_atom
derive (dlist) set_impl mia_atom

derive (eq) ceq annotated_lit
derive (no) ccompare annotated_lit
derive (dlist) set_impl annotated_lit

definition cdcl_mia_export :: \<open>eq_preprocess \<Rightarrow> nat list \<Rightarrow> nat mia_formula \<Rightarrow> ((nat \<Rightarrow> rat) \<times> (nat \<Rightarrow> bool)) option\<close> where
  \<open>cdcl_mia_export = cdcl_mia\<close>

definition rat_of_integers :: \<open>integer \<Rightarrow> integer \<Rightarrow> rat\<close> where
  \<open>rat_of_integers a b = of_int (int_of_integer a) / of_int (int_of_integer b)\<close>

definition integers_of_rat :: \<open>rat \<Rightarrow> integer \<times> integer\<close> where
  \<open>integers_of_rat r = (case quotient_of r of (a, b) \<Rightarrow> (integer_of_int a, integer_of_int b))\<close>

export_code
  cdcl_mia_export Preprocess_Eqs No_Preprocess
  Conj Disj Lit BVar
  LT GT LEQ GEQ EQ
  lp_of_list nat_of_integer rat_of_integers integers_of_rat
  in Haskell module_name MIA_Solver

(* (x\<^sub>0 > 5 \<or> A) \<and> (x\<^sub>0 < 3 \<or> B) *)
definition F :: \<open>var mia_formula\<close> where
  \<open>F = Conj [Disj [Lit True (GT (lp_monom 1 0) 5), BVar True 1],    
              Disj [Lit True (LT (lp_monom 1 0) 3), BVar True 2]]\<close>

(*Shows the clauses we learnt while solving the formula, e.g. *)
(*Here booleans still appear because we are returning the entire trail as explanation*)
(*This is bad, hence the mixed_cs_solver is a better fit for it (still WIP) *)
value \<open>fst (snd (snd (cdcl\<^sub>\<T>_partial (mia_\<T>_solver\<^sub>C Preprocess_Eqs []) ([], map remdups (to_cnf F), [], None))))\<close>

end