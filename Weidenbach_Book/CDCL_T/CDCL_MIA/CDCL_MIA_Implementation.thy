theory CDCL_MIA_Implementation
  imports CDCL_MIA_Preprocessing CDCL_T.CDCL_T_Implementation
begin

(*
interpretation dpll_mia: dpll\<^sub>\<T>_impl mia.theory_entails mia.theory_consistency
  \<open>mia_models (int_vars_set Is)\<close> for Is
  by unfold_locales
*)
interpretation cdcl_mia: cdcl\<^sub>\<T>_impl mia.theory_entails mia.theory_consistency
  \<open>mia_models (int_vars_set Is)\<close> for Is
  by unfold_locales

(*Compared to dpll we can use the conflict component to do the SAT / UNSAT check!*)
definition cdcl_mia :: \<open>'c :: lira_solver_config \<Rightarrow> var list \<Rightarrow> var mia_formula \<Rightarrow> ((nat \<Rightarrow> rat) \<times> (nat \<Rightarrow> bool)) option\<close> where
  \<open>cdcl_mia c Is F = (let II = int_vars_of_list Is;
                          I = int_vars_set II;
                          N = (preprocess_formula I F) in
                          (let (M, _, _, E) = (run_cdcl\<^sub>\<T>_partial (mia_\<T>_solver\<^sub>C c II) N);
                          Ms = map lit_of M
                            in (case E of 
                                  None \<Rightarrow> mia_\<T>_solver c II Ms | 
                                  Some _ \<Rightarrow> None)))\<close>

subsection \<open>Final theorems\<close>
lemma final_trail:
  assumes N: \<open>N = preprocess_formula (int_vars_set II) F\<close>
    and run: \<open>run_cdcl\<^sub>\<T>_partial (mia_\<T>_solver\<^sub>C c II) N = (M, N', U, E)\<close>
  shows \<open>consistent_interp (set (map lit_of M))\<close>
    and \<open>atm_of ` set (map lit_of M) \<subseteq> atms_of_mm (clss_of N)\<close>
    and \<open>N' = map remdups N\<close>
proof -
  have run': \<open>cdcl\<^sub>\<T>_partial (mia_\<T>_solver\<^sub>C c II) ([], map remdups N, [], None) = (M, N', U, E)\<close>
    using run by (auto simp: run_cdcl\<^sub>\<T>_partial_def)
  have dist: \<open>\<forall>C \<in> set (map remdups N). distinct C\<close>
    by auto
  have init: \<open>cdcl_mia.inv\<^sub>\<T> II ([], map remdups N, [], None)\<close>
    using cdcl_mia.init\<^sub>\<T>_inv\<^sub>\<T>[OF dist] by auto
  have \<open>mia_\<T>_solver_correct (int_vars_set II) (mia_\<T>_solver\<^sub>C c II) N\<close>
    using mia_solver_correct N by auto
  then have solver: \<open>mia_\<T>_solver_correct (int_vars_set II) (mia_\<T>_solver\<^sub>C c II) (map remdups N)\<close>
    by (simp add: cdcl_mia.\<T>_solver_correct_remdups)
  have NN: \<open>map remdups N = N'\<close> and inv: \<open>cdcl_mia.inv\<^sub>\<T> II (M, N', U, E)\<close>
    using cdcl_mia.cdcl\<^sub>\<T>_partial_wf_induct[OF refl refl init solver run'] by blast+
  have \<open>consistent_interp (lits_of_l (trail (toS (M, N', U, E))))\<close>
    using inv
    unfolding cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv_def cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_M_level_inv_def
    by (auto simp: cdcl\<^sub>W_restart_mset_state)
  then show \<open>consistent_interp (set (map lit_of M))\<close>
    by (metis lits_of_map_convert set_lit_of_is_lits_of_l toS.simps trail.simps)
  define S where \<open>S = (M, N', U, E)\<close>
  have invS: \<open>cdcl_mia.inv\<^sub>\<T> II S\<close>
    using inv unfolding S_def by auto
  have strange: \<open>cdcl\<^sub>W_restart_mset.no_strange_atm (cdcl_mia.abs_state II (toS S))\<close>
    using invS unfolding cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv_def by blast
  have atmS: \<open>atm_of ` set (map lit_of (raw_trail S)) \<subseteq> atms_of_mm (mset (map mset (raw_init_clss S)))\<close>
    using strange unfolding cdcl\<^sub>W_restart_mset.no_strange_atm_def lits_of_def
    by (force simp: cdcl\<^sub>W_restart_mset_state image_image)
  then have atm': \<open>atm_of ` set (map lit_of M) \<subseteq> atms_of_mm (mset (map mset N'))\<close>
    by (simp add: S_def)
  then show \<open>atm_of ` set (map lit_of M) \<subseteq> atms_of_mm (clss_of N)\<close>
    using NN by (metis cdcl_mia.atms_of_mm_clss_of_remdups)
  show \<open>N' = map remdups N\<close>
    using NN by auto
qed

theorem cdcl_decide_mia_formula_sat:
  assumes "cdcl_mia c Is F = Some (v, \<beta>)"
  shows "sat_mf (of_rat_val v) Is \<beta> F"
proof -
  define II where \<open>II = int_vars_of_list Is\<close>
  define I where \<open>I = int_vars_set II\<close>
  define N where \<open>N = (preprocess_formula I F)\<close>
  obtain M N' U E where run: \<open>run_cdcl\<^sub>\<T>_partial (mia_\<T>_solver\<^sub>C c II) N = (M, N', U, E)\<close>
    using assms using toS.cases by blast 
  define Ms where \<open>Ms = map lit_of M\<close>
  have no_conf: \<open>E = None\<close> using assms run II_def I_def N_def not_None_eq unfolding cdcl_mia_def
    by fastforce
  have vals: \<open>Some (v, \<beta>) = mia_\<T>_solver c II Ms\<close>
    using II_def I_def not_None_eq assms run N_def Ms_def unfolding cdcl_mia_def
      by (metis (no_types, lifting) option.case(1) option.simps(5) split_conv) 
  have atms: \<open>atm_of ` set Ms \<subseteq> atms_of_mm (clss_of N)\<close> and
       cons: \<open>consistent_interp (set Ms)\<close>
    using final_trail[of N II F c M N'] I_def Ms_def N_def run by blast+
  then have no_EQ: \<open>\<forall>L\<in>set Ms. \<not> is_EQ_lit L\<close>
      using no_EQ_preprocess_trail[of Ms] atms using I_def N_def by auto 
  have holds: \<open>\<forall>L \<in> set Ms. mia_holds_lit (of_rat_val v) \<beta> L\<close> and
       integral: \<open>wf_integral (of_rat_val v) I\<close>
    using mia_\<T>_solver_sound[OF vals[symmetric] cons no_EQ] I_def by auto
  then have 1: \<open>of_rat_val v \<Turnstile>\<^sub>r\<^sub>m\<^sub>c\<^sub>s ({}, set Is)\<close>
    using I_def II_def by auto
  have solver: \<open>mia_\<T>_solver_correct I (mia_\<T>_solver\<^sub>C c II) N\<close>
    by (simp add: I_def N_def mia_solver_correct)
  have \<open>conflicting (toS (M, N', U, E)) = None\<close>     
    using raw_conflicting_conv raw_conflicting_noTrue_iff_toS no_conf by blast 
  then have asm: \<open>trail (toS (M, N', U, E)) \<Turnstile>asm clss_of N\<close>
    using cdcl_mia.run_cdcl\<^sub>\<T>_partial_correct[OF run, of \<open>II\<close>] no_conf I_def solver by auto 
  have \<open>lits_of_l (trail (toS (M, N', U, E))) = set Ms\<close>
    by (simp add: Ms_def lits_of_def cdcl\<^sub>W_restart_mset_state image_image)
  then have sat: \<open>\<forall>C \<in> set N. \<exists>L \<in> set C. L \<in> set Ms\<close>
    using asm by (auto simp: true_annots_true_cls true_clss_def true_cls_def)
  have \<open>holds_cnf (of_rat_val v) \<beta> N\<close>
    unfolding holds_cnf_def using holds sat by blast 
  then have 2: \<open>sat_mf_struct (of_rat_val v) \<beta> F\<close>
    using N_def preprocess_formula_correct integral by auto
  show ?thesis
    using 1 2 by (auto simp: sat_mf_def)
qed

theorem cdcl_decide_mia_formula_unsat: 
  assumes "cdcl_mia c Is F = None"
  shows "\<nexists> v \<beta>. sat_mf v Is \<beta> F"
proof 
  define II where \<open>II = int_vars_of_list Is\<close>
  define I where \<open>I = int_vars_set II\<close>
  define N where \<open>N = (preprocess_formula I F)\<close>
  obtain M N' U E where run: \<open>run_cdcl\<^sub>\<T>_partial (mia_\<T>_solver\<^sub>C c II) N = (M, N', U, E)\<close>
    using assms using toS.cases by blast 
  define Ms where \<open>Ms = map lit_of M\<close>
  assume \<open>\<exists>v \<beta>. sat_mf v Is \<beta> F\<close>
  then obtain v \<beta> where sat: \<open>sat_mf v Is \<beta> F\<close> by auto
  then have clauses: \<open>holds_cnf v \<beta> N\<close>
    unfolding sat_mf_def N_def to_cnf_remdups_correct[of v \<beta> F] using to_cnf_correct
    using II_def I_def preprocess_formula_correct by fastforce 
  have integral: \<open>wf_integral v I\<close>
    using sat by (auto simp: sat_mf_def I_def II_def)
  have atms: \<open>atm_of ` set Ms \<subseteq> atms_of_mm (clss_of N)\<close> and
       cons: \<open>consistent_interp (set Ms)\<close>
    using final_trail[of N II F c M N'] I_def Ms_def N_def run by blast+
  then have no_EQ: \<open>\<forall>L\<in>set Ms. \<not> is_EQ_lit L\<close>
    using no_EQ_preprocess_trail[of Ms] atms using I_def N_def by auto 
  have dist: \<open>\<forall>C \<in> set (map remdups N). distinct C\<close> by (simp add: N_def)
  have solver: \<open>mia_\<T>_solver_correct I (mia_\<T>_solver\<^sub>C c II) N\<close>
    using mia_solver_correct by (auto simp: N_def I_def)
  have models: \<open>\<forall>C \<in># mset `# mset N. \<exists>L \<in># C. mia_holds_lit v \<beta> L\<close>
    using clauses by (auto simp: holds_cnf_def)
  then have sat_t: \<open>mia.satisfiable\<^sub>\<T> I (set_mset (clss_of N))\<close>
    using mia_satisfiable\<^sub>\<T>_iff_model[of \<open>int_vars_set II\<close> \<open>clss_of N\<close>] models integral
    unfolding I_def by auto
  show \<open>False\<close> proof(cases \<open>E \<noteq> None\<close>)
    case True
    then have \<open>conflicting (toS (M, N', U, E)) \<noteq> None\<close>
      using raw_conflicting_conv raw_conflicting_noTrue_iff_toS by blast 
    then show ?thesis 
      using sat_t cdcl_mia.run_cdcl\<^sub>\<T>_partial_correct[OF run, of \<open>II\<close>] solver I_def by auto
  next
    case False
    then have vals: \<open>mia_\<T>_solver c II Ms = None\<close>
      using assms unfolding cdcl_mia_def
      using II_def I_def Ms_def N_def run by auto 
    have none: \<open>E = None\<close> using False by auto 
    then have \<open>conflicting (toS (M, N', U, E)) = None\<close> 
      using raw_conflicting_conv raw_conflicting_noTrue_iff_toS by blast
    then have H: \<open>mia_theory_consistency (lits_of_l (trail (toS (M, N', U, E)))) I\<close>
      using cdcl_mia.run_cdcl\<^sub>\<T>_partial_correct[OF run] solver I_def by fastforce 
    have \<open>lits_of_l (trail (toS (M, N', U, E))) = set Ms\<close>
      by (simp add: Ms_def lits_of_def cdcl\<^sub>W_restart_mset_state image_image)
    then show ?thesis using mia_\<T>_solver_complete[OF vals no_EQ]
      using H I_def by auto
  qed
qed

subsection \<open>Code gen test\<close>
(*Code gen test*)
derive (eq) ceq literal
derive (no) ccompare literal
derive (monad) set_impl literal

derive (eq) ceq mia_atom
derive (no) ccompare mia_atom
derive (monad) set_impl mia_atom

derive (eq) ceq annotated_lit
derive (no) ccompare annotated_lit
derive (monad) set_impl annotated_lit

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

value [code] \<open>map_option (\<lambda>(v, \<beta>). (v 0, [\<beta> 1, \<beta> 2])) (cdcl_mia Preprocess_Eqs [0] F)\<close>

end