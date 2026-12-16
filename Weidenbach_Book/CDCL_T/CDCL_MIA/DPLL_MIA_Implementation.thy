theory DPLL_MIA_Implementation
  imports CDCL_MIA_Preprocessing CDCL_T.DPLL_T_Implementation
begin

section \<open>DPLL(MIA)\<close>

interpretation dpll_mia: dpll\<^sub>\<T>_impl theory_entails_clauses_mia theory_consistency_mia \<open>int_vars_set Is\<close> for Is
  using ax1 ax2 ax3 by unfold_locales

definition dpll_mia :: \<open>'c :: lira_solver_config \<Rightarrow> var list \<Rightarrow> var mia_formula \<Rightarrow> ((nat \<Rightarrow> rat) \<times> (nat \<Rightarrow> bool)) option\<close> where
  \<open>dpll_mia c Is F = (let II = int_vars_of_list Is;
                          I = int_vars_set II;
                          N = (preprocess_formula I F);
                         (M, _) = (dpll\<^sub>\<T>_partial (mia_\<T>_solver\<^sub>C c II) ([], N));
                          Ms = map lit_of M 
                            in (if \<forall>C \<in> set N. \<exists>L \<in> set C. L \<in> set Ms 
                                then mia_model c II Ms else None))\<close>

subsection \<open>Final theorems\<close>
lemma final_trail:
  assumes N: \<open>N = preprocess_formula (int_vars_set II) F\<close>
    and run: \<open>dpll\<^sub>\<T>_partial (mia_\<T>_solver\<^sub>C c II) ([], N) = (M, N')\<close>
  shows \<open>consistent_interp (set (map lit_of M))\<close>
    and \<open>atm_of ` set (map lit_of M) \<subseteq> atms_of_mm (clss_of N)\<close>
    and \<open>N' = N\<close>
proof -
  have init: \<open>dpll\<^sub>W_all_inv (dpll_mia.state\<^sub>\<T> II (toS' ([], N)))\<close>
    by (auto simp: dpll\<^sub>W_all_inv_def)
  have solver: \<open>dpll_mia.\<T>_solver_correct II (mia_\<T>_solver\<^sub>C c II) N\<close>
    using mia_solver_correct N by simp
  have NN: \<open>N = N'\<close> and inv: \<open>dpll\<^sub>W_all_inv (dpll_mia.state\<^sub>\<T> II (toS' (M, N')))\<close>
    using dpll_mia.dpll\<^sub>\<T>_partial_wf_induct[OF refl refl init run solver] by blast+
  show \<open>consistent_interp (set (map lit_of M))\<close>
    using inv by (auto simp: dpll\<^sub>W_all_inv_def lits_of_def) 
  show \<open>atm_of ` set (map lit_of M) \<subseteq> atms_of_mm (clss_of N)\<close>
    using inv NN
    apply (auto simp: dpll\<^sub>W_all_inv_def lits_of_def)
    by (metis (no_types, lifting) Un_absorb2 dpll_mia.atms_of_mm_simple_clss_theory_subset 
        image_image in_set_image_subsetD multiset.set_map set_mset_mset) 
  show \<open>N' = N\<close>
    using NN by auto
qed

theorem dpll_decide_mia_formula_sat:
  assumes "dpll_mia c Is F = Some (v, \<beta>)"
  shows "sat_mf (of_rat_val v) Is \<beta> F"
proof -
  define II where \<open>II = int_vars_of_list Is\<close>
  define I where \<open>I = int_vars_set II\<close>
  define N where \<open>N = (preprocess_formula I F)\<close>
  obtain M N' where run: \<open>dpll\<^sub>\<T>_partial (mia_\<T>_solver\<^sub>C c II) ([], N) = (M, N')\<close>
    using assms using prod.exhaust by blast
  define Ms where \<open>Ms = map lit_of M\<close>
  have sat: \<open>\<forall>C \<in> set N. \<exists>L \<in> set C. L \<in> set Ms\<close>
    using assms run unfolding dpll_mia_def N_def II_def I_def Ms_def
    by (auto simp: Let_def split: if_splits prod.splits)
  have model: \<open>mia_model c II Ms = Some (v, \<beta>)\<close>
    using assms run II_def I_def Ms_def N_def sat unfolding dpll_mia_def by auto
  then have bv: \<open>\<beta> = bool_val Ms\<close> unfolding mia_model_def by auto
  have atms: \<open>atm_of ` set Ms \<subseteq> atms_of_mm (clss_of N)\<close> and
       cons: \<open>consistent_interp (set Ms)\<close>
    using final_trail[of N II F c M N'] I_def Ms_def N_def run by blast+
  then have no_EQ: \<open>\<forall>L\<in>set Ms. \<not> is_EQ_lit L\<close>
    using no_EQ_preprocess_trail[of Ms] atms using I_def N_def by auto 
  have holds: \<open>\<forall>L \<in> set Ms. holds_lit (of_rat_val v) \<beta> L\<close> and
       integral: \<open>wf_integral (of_rat_val v) I\<close>
    using mia_\<T>_solver_sound[OF _ cons no_EQ, of c II v] model bv by (auto simp add: I_def)
  then have 1: \<open>of_rat_val v \<Turnstile>\<^sub>r\<^sub>m\<^sub>c\<^sub>s ({}, set Is)\<close>
    using I_def II_def by auto
  have \<open>holds_cnf (of_rat_val v) \<beta> N\<close>
    using holds sat unfolding holds_cnf_def by blast
  then have 2: \<open>sat_mf_struct (of_rat_val v) \<beta> F\<close>
    using N_def preprocess_formula_correct integral by auto
  show ?thesis
    using 1 2 by (auto simp: sat_mf_def)
qed

theorem dpll_decide_mia_formula_unsat:
  assumes "dpll_mia c Is F = None"
  shows "\<nexists> v \<beta>. sat_mf v Is \<beta> F"
proof -
  define II where \<open>II = int_vars_of_list Is\<close>
  define I where \<open>I = int_vars_set II\<close>
  define N where \<open>N = (preprocess_formula I F)\<close>
  obtain M N' where run: \<open>dpll\<^sub>\<T>_partial (mia_\<T>_solver\<^sub>C c II) ([], N) = (M, N')\<close>
    using assms using prod.exhaust by blast
  define Ms where \<open>Ms = map lit_of M\<close>
  show ?thesis
  proof
    assume \<open>\<exists>v \<beta>. sat_mf v Is \<beta> F\<close>
    then obtain v \<beta> where sat: \<open>sat_mf v Is \<beta> F\<close>
      by auto
    then have clauses: \<open>holds_cnf v \<beta> N\<close>
      unfolding sat_mf_def N_def
      using II_def I_def by (metis int_vars_set_of_list preprocess_formula_correct satisfies_real_mixed_constraints.simps)
    have integral: \<open>wf_integral v I\<close>
      using sat by (auto simp: sat_mf_def I_def II_def)
    have sat_t: \<open>dpll_mia.satisfiable\<^sub>\<T> II (set_mset (clss_of N))\<close>
      unfolding theory_mia.satisfiable\<^sub>\<T>_iff_model II_def using integral clauses
        by (intro exI[of _ v] exI[of _ \<beta>]) (auto simp: holds_cnf_def I_def II_def)
    have atms: \<open>atm_of ` set Ms \<subseteq> atms_of_mm (clss_of N)\<close> and
         cons: \<open>consistent_interp (set Ms)\<close>
      using final_trail[of N II F c M N'] I_def Ms_def N_def run by blast+
    then have no_EQ: \<open>\<forall>L\<in>set Ms. \<not> is_EQ_lit L\<close>
      using no_EQ_preprocess_trail[of Ms] atms using I_def N_def by auto 
    have dis: \<open>\<not>(\<forall>C \<in> set N. \<exists>L \<in> set C. L \<in> set Ms) \<or> mia_model c II Ms = None\<close>
      using run assms II_def I_def N_def Ms_def unfolding dpll_mia_def
      by (auto simp: Let_def split: if_splits prod.splits)
    then show \<open>False\<close>
    proof (elim disjE)
      assume \<open>\<not> (\<forall>C\<in>set N. \<exists>L\<in>set C. L \<in> set Ms)\<close>
      then show ?thesis
        sorry
    next
      assume \<open>mia_model c II Ms = None\<close>
      then have \<open>mia_\<T>_solver c II Ms = None\<close>
        by auto
      then have \<open>\<not> theory_consistency_mia (set Ms) (int_vars_set II)\<close>
        using mia_\<T>_solver_complete[of c II Ms] no_EQ by auto
      then show ?thesis
        sorry
    qed
  qed
qed

(*
  proof
    assume \<open>\<exists>v \<beta>. sat_mf v Is \<beta> F\<close>
    then obtain v \<beta> where sat: \<open>sat_mf v Is \<beta> F\<close>
      by auto
    then have clauses: \<open>holds_cnf v \<beta> N\<close>
      unfolding sat_mf_def N_def
      using II_def I_def by (metis int_vars_set_of_list preprocess_formula_correct satisfies_real_mixed_constraints.simps)
    have integral: \<open>wf_integral v I\<close>
      using sat by (auto simp: sat_mf_def I_def II_def)
    have sat_t: \<open>dpll_mia.satisfiable\<^sub>\<T> II (set_mset (clss_of N))\<close>
      unfolding theory_mia.satisfiable\<^sub>\<T>_iff_model II_def using integral clauses
        by (intro exI[of _ v] exI[of _ \<beta>]) (auto simp: holds_cnf_def I_def II_def)
    have dis: \<open>\<not>(\<forall>C \<in> set N. \<exists>L \<in> set C. L \<in> set Ms) \<or> mia_model c II Ms = None\<close>
      using run assms II_def I_def N_def Ms_def unfolding dpll_mia_def
      by (auto simp: Let_def split: if_splits prod.splits)
    have cons: \<open>consistent_interp (set Ms)\<close>
      and atms: \<open>atm_of ` set Ms \<subseteq> atms_of_mm (clss_of N)\<close>
      using final_trail[of N II F c M N'] run I_def N_def Ms_def by blast+
    have solver: \<open>dpll_mia.\<T>_solver_correct II (mia_\<T>_solver\<^sub>C c II) N\<close>
      unfolding N_def using mia_solver_correct by (simp add: I_def)
    have model: \<open>(M \<Turnstile>asm (clss_of N) \<and> theory_consistency_mia (lits_of_l M) I)\<close>
      using dpll_mia.dpll\<^sub>\<T>_partial_correct[OF run solver] using II_def I_def sat_t by auto
    show \<open>False\<close>
      using dis proof (elim disjE)
      assume \<open>\<not> (\<forall>C\<in>set N. \<exists>L\<in>set C. L \<in> set Ms)\<close>
      then show \<open>False\<close> using model Ms_def
        by (simp add: true_annots_true_cls true_clss_def true_cls_def lits_of_def; blast)
    next
      have found: \<open>mia_\<T>_solver c II Ms \<noteq> None\<close>
          proof (rule ccontr)
      assume A: \<open>\<not> mia_\<T>_solver c II Ms \<noteq> None\<close>
      have \<open>\<forall>L\<in>set Ms. \<not> is_EQ_lit L\<close> unfolding Ms_def N_def using atms no_EQ_preprocess_formula_atom
        using I_def Ms_def N_def by (metis image_subset_iff is_EQ_lit_def)
      then have \<open>\<not> (theory_consistency_mia (lits_of_l M) I)\<close>
        using mia_solver_unsat_incons I_def II_def
        using II_def Ms_def A by (metis mia_\<T>_solver_def set_lit_of_is_lits_of_l)
      then show \<open>False\<close> using model by auto
    qed
      assume \<open>mia_model c II Ms = None\<close>
      then show \<open>False\<close> using found by (simp add: mia_model_def)
    qed
  qed
qed
*)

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

definition dpll_mia_export :: \<open>eq_preprocess \<Rightarrow> nat list \<Rightarrow> nat mia_formula \<Rightarrow> ((nat \<Rightarrow> rat) \<times> (nat \<Rightarrow> bool)) option\<close> where
  \<open>dpll_mia_export = dpll_mia\<close>

definition rat_of_integers :: \<open>integer \<Rightarrow> integer \<Rightarrow> rat\<close> where
  \<open>rat_of_integers a b = of_int (int_of_integer a) / of_int (int_of_integer b)\<close>

definition integers_of_rat :: \<open>rat \<Rightarrow> integer \<times> integer\<close> where
  \<open>integers_of_rat r = (case quotient_of r of (a, b) \<Rightarrow> (integer_of_int a, integer_of_int b))\<close>

export_code
  dpll_mia_export Preprocess_Eqs No_Preprocess
  Conj Disj Lit BVar
  LT GT LEQ GEQ EQ
  lp_of_list nat_of_integer rat_of_integers integers_of_rat
  in Haskell module_name MIA_Solver_Alt

(* (x\<^sub>0 > 5 \<or> A) \<and> (x\<^sub>0 < 3 \<or> B) *)
definition F :: \<open>var mia_formula\<close> where
  \<open>F = Conj [Disj [Lit True (GT (lp_monom 1 0) 5), BVar True 1],    
              Disj [Lit True (LT (lp_monom 1 0) 3), BVar True 2]]\<close>

value [code] \<open>map_option (\<lambda>(v, \<beta>). (v 0, [\<beta> 1, \<beta> 2])) (dpll_mia Preprocess_Eqs [0] F)\<close>

end