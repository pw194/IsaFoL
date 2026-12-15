theory CDCL_MIA_Implementation
  imports CDCL_MIA_Preprocessing CDCL_T.CDCL_T_Implementation
begin

interpretation cdcl_mia: cdcl\<^sub>\<T>_impl theory_entails_clauses_mia theory_consistency_mia \<open>int_vars_set Is\<close> for Is
  using ax1 ax2 ax3 by unfold_locales

lemma mia_solver_correct: \<open>cdcl_mia.\<T>_solver_correct Is (mia_\<T>_solver\<^sub>C c Is) (preprocess_formula (int_vars_set Is) F)\<close>
proof (intro cdcl_mia.\<T>_solver_correctI)
  fix Ms
  assume cons: \<open>consistent_interp (set Ms)\<close> and 
         atms: \<open>atm_of ` set Ms = atms_of_mm (clss_of (preprocess_formula (int_vars_set Is) F))\<close> and
         none: \<open>mia_\<T>_solver\<^sub>C c Is Ms = None\<close>
  define \<beta> where \<open>\<beta> = (\<lambda> b. Pos (BoolAtom b) \<in> set Ms)\<close>
  then have some: \<open>mia_\<T>_solver c Is Ms \<noteq> None\<close>
    using none by (metis is_none_code(2) is_none_simps(1) mia_\<T>_solver\<^sub>C_def) 
  then have \<open>mixed_cs_solver c (constraint_list_of Ms) Is \<noteq> None\<close>
    by (auto simp: mia_\<T>_solver_def)
  then obtain v where mcs:  \<open>v \<Turnstile>\<^sub>m\<^sub>c\<^sub>s (set (constraint_list_of Ms), int_vars_set Is)\<close> 
                 and rmcs: \<open>of_rat_val v \<Turnstile>\<^sub>r\<^sub>m\<^sub>c\<^sub>s (set (constraint_list_of Ms), int_vars_set Is)\<close>
    using mixed_cs_solver_sat by blast 
  then have integral: \<open>wf_integral (of_rat_val v) (int_vars_set Is)\<close>
      by auto 
  have \<open>\<forall>L\<in>set Ms. \<not> is_EQ_lit L\<close> using atms no_EQ_preprocess_formula_atom
    by (metis imageI is_EQ_lit_def) 
  then have H: \<open>\<And>\<beta>. (\<forall>L \<in> set Ms. is_arith_lit L \<longrightarrow> holds_lit (of_rat_val v) \<beta> L)\<close>
    using constraint_list_of_correct
    using rmcs satisfies_real_mixed_constraints.simps by blast 
  have \<open>\<forall>L \<in> set Ms. holds_lit (of_rat_val v) \<beta> L\<close>
      using H \<beta>_def cons holds_bool_lit_from_list by blast 
    then show \<open>theory_consistency_mia (set Ms) (int_vars_set Is)\<close>
      unfolding theory_consistency_mia_def using integral by auto 
next
  fix Ms \<eta>
  assume cons: \<open>consistent_interp (set Ms)\<close> and
         atms: \<open>atm_of ` set Ms \<subseteq> atms_of_mm (clss_of (preprocess_formula (int_vars_set Is) F))\<close> and
         some\<^sub>C: \<open>mia_\<T>_solver\<^sub>C c Is Ms = Some \<eta>\<close>
  then have none: \<open>mia_\<T>_solver c Is Ms = None\<close>
    by (metis Option.is_none_def mia_\<T>_solver\<^sub>C_def option.simps(3)) 
  then have sub: \<open>set \<eta> \<subseteq> set Ms\<close> (is \<open>?A\<close>)
    using some\<^sub>C by (metis is_none_simps(1) mia_\<T>_solver\<^sub>C_def option.inject set_eq_subset) 
  have no_eqs: \<open>\<forall>L\<in>set Ms. \<not> is_EQ_lit L\<close> using atms no_EQ_preprocess_formula_atom
    by (metis imageI is_EQ_lit_def subset_iff) 
  have inc: \<open>\<not> theory_consistency_mia (set \<eta>) (int_vars_set Is)\<close> (is \<open>?B\<close>)
    using mia_solver_unsat_incons[OF no_eqs, of c Is]
    using none some\<^sub>C by (metis is_none_code(1) mia_\<T>_solver\<^sub>C_def mia_\<T>_solver_def option.inject) 
  have tent: \<open>theory_entails_clauses_mia (int_vars_set Is) {#mset (remdups (map uminus \<eta>))#}\<close> (is \<open>?C\<close>)
    using theory_inconsistent_negation_valid[OF inc] by auto 
  show \<open>?A \<and> ?B \<and> ?C\<close>
    using sub inc tent by auto
qed

(*Compared to dpll we can use the conflict component to do the SAT / UNSAT check!*)
definition cdcl_mia :: \<open>'c :: lira_solver_config \<Rightarrow> var list \<Rightarrow> var mia_formula \<Rightarrow> ((nat \<Rightarrow> rat) \<times> (nat \<Rightarrow> bool)) option\<close> where
  \<open>cdcl_mia c Is F = (let II = int_vars_of_list Is;
                          I = int_vars_set II;
                          N = (preprocess_formula I F) in
                          (let (M, _, _, E) = (run_cdcl\<^sub>\<T>_partial (mia_\<T>_solver\<^sub>C c II) N);
                          Ms = map lit_of M
                            in (case E of 
                                  None \<Rightarrow> mia_model c II Ms | 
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
  have \<open>cdcl_mia.\<T>_solver_correct II (mia_\<T>_solver\<^sub>C c II) N\<close>
    using mia_solver_correct N by auto
  then have solver: \<open>cdcl_mia.\<T>_solver_correct II (mia_\<T>_solver\<^sub>C c II) (map remdups N)\<close>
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
  have vals: \<open>Some (v, \<beta>) = mia_model c II Ms\<close>
    using II_def I_def not_None_eq assms run N_def Ms_def unfolding cdcl_mia_def
      by (metis (no_types, lifting) option.case(1) option.simps(5) split_conv) 
  have atms: \<open>atm_of ` set Ms \<subseteq> atms_of_mm (clss_of N)\<close> and
       cons: \<open>consistent_interp (set Ms)\<close>
    using final_trail[of N II F c M N'] I_def Ms_def N_def run by blast+
  then have noEQ: \<open>\<forall>L\<in>set Ms. \<not> is_EQ_lit L\<close>
    using no_EQ_preprocess_formula_atom
    using I_def N_def by (metis in_set_image_subsetD is_EQ_lit_def)
  have holds: \<open>\<forall>L \<in> set Ms. holds_lit (of_rat_val v) \<beta> L\<close> and
       integral: \<open>wf_integral (of_rat_val v) I\<close>
    using mia_model_correct_some[OF vals[symmetric] cons noEQ] I_def by auto
  then have 1: \<open>of_rat_val v \<Turnstile>\<^sub>r\<^sub>m\<^sub>c\<^sub>s ({}, set Is)\<close>
    using I_def II_def by auto
  have solver: \<open>cdcl_mia.\<T>_solver_correct II (mia_\<T>_solver\<^sub>C c II) N\<close>
    by (simp add: I_def N_def mia_solver_correct)
  have \<open>conflicting (toS (M, N', U, E)) = None\<close>     
    using raw_conflicting_conv raw_conflicting_noTrue_iff_toS no_conf by blast 
  then have asm: \<open>trail (toS (M, N', U, E)) \<Turnstile>asm clss_of N\<close>
    using cdcl_mia.run_cdcl\<^sub>\<T>_partial_correct[OF run solver] no_conf by auto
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
  then have noEQ: \<open>\<forall>L\<in>set Ms. \<not> is_EQ_lit L\<close>
    using no_EQ_preprocess_formula_atom
    using I_def N_def by (metis in_set_image_subsetD is_EQ_lit_def)
  have dist: \<open>\<forall>C \<in> set (map remdups N). distinct C\<close> by (simp add: N_def)
  have solver: \<open>cdcl_mia.\<T>_solver_correct II (mia_\<T>_solver\<^sub>C c II) N\<close>
    using mia_solver_correct by (auto simp: N_def I_def)
  have models: \<open>\<forall>C \<in># mset `# mset N. \<exists>L \<in># C. holds_lit v \<beta> L\<close>
    using clauses by (auto simp: holds_cnf_def)
  then have sat_t: \<open>cdcl_mia.satisfiable\<^sub>\<T> II (set_mset (clss_of N))\<close>
    using theory_mia.satisfiable\<^sub>\<T>_iff_model[of \<open>int_vars_set II\<close> \<open>clss_of N\<close>] models integral
    unfolding I_def by auto
  show \<open>False\<close> proof(cases \<open>E \<noteq> None\<close>)
    case True
    then have \<open>conflicting (toS (M, N', U, E)) \<noteq> None\<close>
      using raw_conflicting_conv raw_conflicting_noTrue_iff_toS by blast 
    then show ?thesis 
      using sat_t cdcl_mia.run_cdcl\<^sub>\<T>_partial_correct[OF run solver] by auto
  next
    case False
    then have vals: \<open>mia_model c II Ms = None\<close>
      using assms unfolding cdcl_mia_def
      using II_def I_def Ms_def N_def run by auto 
    have none: \<open>E = None\<close> using False by auto 
    then have \<open>conflicting (toS (M, N', U, E)) = None\<close> 
      using raw_conflicting_conv raw_conflicting_noTrue_iff_toS by blast
    then have H: \<open>theory_consistency_mia (lits_of_l (trail (toS (M, N', U, E)))) I\<close>
      using cdcl_mia.run_cdcl\<^sub>\<T>_partial_correct[OF run solver] I_def by fastforce 
    have \<open>lits_of_l (trail (toS (M, N', U, E))) = set Ms\<close>
      by (simp add: Ms_def lits_of_def cdcl\<^sub>W_restart_mset_state image_image)
    then show ?thesis using mia_model_correct_none[OF vals noEQ]
      using H I_def by auto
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

value [code] \<open>map_option (\<lambda>(v, \<beta>). (v 0, [\<beta> 1, \<beta> 2])) (cdcl_mia Preprocess_Eqs [0] F)\<close>


end