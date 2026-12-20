theory CDCL_MIA_Implementation_Abs
  imports CDCL_MIA_Abstraction CDCL_T.CDCL_T_Implementation
begin

interpretation cdcl_mia_abs: cdcl\<^sub>\<T>_impl theory_entails_clauses_mia_abs theory_consistency_mia_abs
  \<open>Ctx (int_vars_set Is) \<phi>\<close> for Is and \<phi> :: \<open>nat \<Rightarrow> var mia_atom\<close>
  using ax1_abs ax2_abs ax3_abs by unfold_locales

definition cdcl_mia :: \<open>'c :: lira_solver_config \<Rightarrow> var list \<Rightarrow> var mia_formula \<Rightarrow> ((nat \<Rightarrow> rat) \<times> (nat \<Rightarrow> bool)) option\<close> where
  \<open>cdcl_mia c Is F = (let II = int_vars_of_list Is;
                          I = int_vars_set II;
                          (N, atms) = abstract (preprocess_formula I F) in
                          (let (M, _, _, E) = (run_cdcl\<^sub>\<T>_partial (mia_\<T>_solver_abs\<^sub>C c II (nth atms)) N);
                          Ms = map lit_of M
                            in (case E of 
                                  None \<Rightarrow> mia_\<T>_solver_abs c II (nth atms) Ms | 
                                  Some _ \<Rightarrow> None)))\<close>

subsection \<open>Final theorems\<close>
lemma final_trail_abs:
  assumes ren: \<open>rename_clauses \<phi> N = preprocess_formula (int_vars_set II) F\<close>
    and inj: \<open>inj_on \<phi> (atms_of_mm (clss_of N))\<close>
    and run: \<open>run_cdcl\<^sub>\<T>_partial (mia_\<T>_solver_abs\<^sub>C c II \<phi>) N = (M, N', U, E)\<close>
  shows \<open>consistent_interp (set (map lit_of M))\<close>
    and \<open>atm_of ` set (map lit_of M) \<subseteq> atms_of_mm (clss_of N)\<close>
    and \<open>N' = map remdups N\<close>
proof -
  have run': \<open>cdcl\<^sub>\<T>_partial (mia_\<T>_solver_abs\<^sub>C c II \<phi>) ([], map remdups N, [], None) = (M, N', U, E)\<close>
    using run by (auto simp: run_cdcl\<^sub>\<T>_partial_def)
  have dist: \<open>\<forall>C \<in> set (map remdups N). distinct C\<close>
    by auto
  have init: \<open>cdcl_mia_abs.inv\<^sub>\<T> II \<phi> ([], map remdups N, [], None)\<close>
    using cdcl_mia_abs.init\<^sub>\<T>_inv\<^sub>\<T>[OF dist] by auto
  have \<open>cdcl_mia_abs.\<T>_solver_correct II \<phi> (mia_\<T>_solver_abs\<^sub>C c II \<phi>) N\<close>
    using mia_solver_abs_correct[OF ren inj] by auto
  then have solver: \<open>cdcl_mia_abs.\<T>_solver_correct II \<phi> (mia_\<T>_solver_abs\<^sub>C c II \<phi>) (map remdups N)\<close>
    by (simp add: cdcl_mia_abs.\<T>_solver_correct_remdups)
  have NN: \<open>map remdups N = N'\<close> and inv: \<open>cdcl_mia_abs.inv\<^sub>\<T> II \<phi> (M, N', U, E)\<close>
    using cdcl_mia_abs.cdcl\<^sub>\<T>_partial_wf_induct[OF refl refl init solver run'] by blast+
  have \<open>consistent_interp (lits_of_l (trail (toS (M, N', U, E))))\<close>
    using inv
    unfolding cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv_def cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_M_level_inv_def
    by (auto simp: cdcl\<^sub>W_restart_mset_state)
  then show \<open>consistent_interp (set (map lit_of M))\<close>
    by (metis lits_of_map_convert set_lit_of_is_lits_of_l toS.simps trail.simps)
  define S where \<open>S = (M, N', U, E)\<close>
  have invS: \<open>cdcl_mia_abs.inv\<^sub>\<T> II \<phi> S\<close>
    using inv unfolding S_def by auto
  have strange: \<open>cdcl\<^sub>W_restart_mset.no_strange_atm (cdcl_mia_abs.abs_state II \<phi> (toS S))\<close>
    using invS unfolding cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv_def by blast
  have atmS: \<open>atm_of ` set (map lit_of (raw_trail S)) \<subseteq> atms_of_mm (mset (map mset (raw_init_clss S)))\<close>
    using strange unfolding cdcl\<^sub>W_restart_mset.no_strange_atm_def lits_of_def
    by (force simp: cdcl\<^sub>W_restart_mset_state image_image)
  then have atm': \<open>atm_of ` set (map lit_of M) \<subseteq> atms_of_mm (mset (map mset N'))\<close>
    by (simp add: S_def)
  then show \<open>atm_of ` set (map lit_of M) \<subseteq> atms_of_mm (clss_of N)\<close>
    using NN by (metis cdcl_mia_abs.atms_of_mm_clss_of_remdups)
  show \<open>N' = map remdups N\<close>
    using NN by auto
qed

theorem cdcl_decide_mia_formula_sat:
  assumes "cdcl_mia c Is F = Some (v, \<beta>)"
  shows "sat_mf (of_rat_val v) Is \<beta> F"
  oops
(*
proof -
  define II where \<open>II = int_vars_of_list Is\<close>
  define I where \<open>I = int_vars_set II\<close>
  obtain N atms where abs: \<open>abstract (preprocess_formula I F) = (N, atms)\<close>
    by (cases \<open>abstract (preprocess_formula I F)\<close>) auto
  obtain M N' U E where run: \<open>run_cdcl\<^sub>\<T>_partial (mia_\<T>_solver_abs\<^sub>C c II (nth atms)) N = (M, N', U, E)\<close>
    using assms using toS.cases by blast 
  define Ms where \<open>Ms = map lit_of M\<close>
  have no_conf: \<open>E = None\<close> using abs assms run II_def I_def not_None_eq unfolding cdcl_mia_def
    by fastforce
  have vals: \<open>Some (v, \<beta>) = mia_\<T>_solver_abs c II (nth atms) Ms\<close>
    using II_def I_def not_None_eq assms run abs Ms_def unfolding cdcl_mia_def
    by (metis (no_types, lifting) option.case(1) option.simps(5) split_conv)
*)

theorem cdcl_decide_mia_formula_unsat: 
  assumes "cdcl_mia c Is F = None"
  shows "\<nexists> v \<beta>. sat_mf v Is \<beta> F"
  oops

subsection \<open>Code gen test\<close>
derive (eq) ceq literal
derive (no) ccompare literal
derive (dlist) set_impl literal

derive (eq) ceq annotated_lit
derive (no) ccompare annotated_lit
derive (dlist) set_impl annotated_lit

(*Code gen test*)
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