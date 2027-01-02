theory CDCL_MIA_T_Solver
  imports CDCL_MIA_Preprocessing
begin

section \<open>The \<T>_solver\<close>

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
  shows \<open>mia_holds_lit v (bool_val Ms) L\<close>
  using assms
  by (cases L) (auto simp: bool_val_def consistent_interp_def is_arith_lit_def is_arith_atom_def 
                split: mia_atom.splits)

lemma mia_\<T>_solver_some:
  assumes some: \<open>mia_\<T>_solver c II Ms = Some (v, \<beta>)\<close> and
          cons: \<open>consistent_interp (set Ms)\<close> and
         no_EQ: \<open>\<forall>L \<in> set Ms. \<not> is_EQ_lit L\<close>
        shows \<open>wf_integral (of_rat_val v) (int_vars_set II)\<close> and
              \<open>\<forall>L \<in> set Ms. mia_holds_lit (of_rat_val v) \<beta> L\<close>
proof -
  have \<open>(mixed_cs_solver c (constraint_list_of Ms) II) = Some v\<close> and 
   bv: \<open>\<beta> = bool_val Ms\<close>
    using some by (auto simp: mia_\<T>_solver_def)
  then have rmcs: \<open>of_rat_val v \<Turnstile>\<^sub>r\<^sub>m\<^sub>c\<^sub>s (set (constraint_list_of Ms), int_vars_set II)\<close>
    using mixed_cs_solver_sat(2)[of c \<open>(constraint_list_of Ms)\<close> II v] by auto
  then show \<open>wf_integral (of_rat_val v) (int_vars_set II)\<close>
    by auto
  have arith: \<open>\<forall>L \<in> set Ms. is_arith_lit L \<longrightarrow> mia_holds_lit (of_rat_val v) \<beta> L\<close> for \<beta>
    using constraint_list_of_correct[OF no_EQ] rmcs by auto
  show \<open>\<forall>L \<in> set Ms. mia_holds_lit (of_rat_val v) \<beta> L\<close>
    using arith holds_bool_lit_from_list[OF cons] bv by auto
qed

lemma mia_\<T>_solver_none:
  assumes none: \<open>mia_\<T>_solver c II Ms = None\<close> and 
         no_EQ: \<open>\<forall>L \<in> set Ms. \<not> is_EQ_lit L\<close>
  shows \<open>\<not> mia_theory_consistency (set Ms) (int_vars_set II)\<close>
proof
  have none': \<open>mixed_cs_solver c (constraint_list_of Ms) II = None\<close>
    using none by (simp add: mia_\<T>_solver_def) 
  assume \<open>mia_theory_consistency (set Ms) (int_vars_set II)\<close>
  then obtain w \<beta> where integral: \<open>wf_integral w (int_vars_set II)\<close> and
                        holds: \<open>\<forall>L \<in> set Ms. mia_holds_lit w \<beta> L\<close>
    by (auto simp: mia_consistency_iff)
  have \<open>w \<Turnstile>\<^sub>r\<^sub>m\<^sub>c\<^sub>s (set (constraint_list_of Ms), int_vars_set II)\<close>
    using constraint_list_of_correct[OF no_EQ] holds integral by auto
  then show False
     using mixed_cs_solver_unsat(2)[OF none'] by auto
qed

lemma mia_\<T>_solver_sound: \<open>mia.\<T>_solver_sound (int_vars_set II) (mia_\<T>_solver\<^sub>C c II) (preprocess_formula (int_vars_set II) F)\<close>
proof (intro mia.\<T>_solver_soundI)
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
  have inc: \<open>\<not> mia_theory_consistency (set \<eta>) (int_vars_set II)\<close> (is \<open>?B\<close>)
    using mia_\<T>_solver_none[OF none'] no_EQ_preprocess_trail[of Ms II F]
          atms some\<^sub>C constraint_list_of_filter_arith[of \<eta>] sub by auto 
  have tent: \<open>mia_theory_entails (int_vars_set II) {#mset (remdups (map uminus \<eta>))#}\<close> (is \<open>?C\<close>)
    using mia.theory_inconsistent_negation_valid[OF inc] by auto 
  show \<open>?A \<and> ?B \<and> ?C\<close>
    using sub inc tent by auto
qed

lemma mia_\<T>_solver_complete: \<open>mia.\<T>_solver_complete (int_vars_set II) (mia_\<T>_solver\<^sub>C c II) (preprocess_formula (int_vars_set II) F)\<close>
proof (intro mia.\<T>_solver_completeI)
  fix Ms
  assume cons: \<open>consistent_interp (set Ms)\<close> and 
         atms: \<open>atm_of ` set Ms = atms_of_mm (clss_of (preprocess_formula (int_vars_set II) F))\<close> and
         none: \<open>mia_\<T>_solver\<^sub>C c II Ms = None\<close>
  then obtain v \<beta> where some: \<open>mia_\<T>_solver c II Ms = Some (v, \<beta>)\<close>
    using none unfolding mia_\<T>_solver\<^sub>C_def
    by (metis is_none_code(1) option.distinct(1) option.exhaust prod.exhaust) 
  then have integral: \<open>wf_integral (of_rat_val v) (int_vars_set II)\<close> and
                 all: \<open>\<forall>L \<in> set Ms. mia_holds_lit (of_rat_val v) \<beta> L\<close>
  using mia_\<T>_solver_some[OF some cons] no_EQ_preprocess_trail[of Ms II F] atms by auto
  show \<open>mia_theory_consistency (set Ms) (int_vars_set II)\<close>
    using integral all mia_consistency_iff[of \<open>set Ms\<close> \<open>int_vars_set II\<close>] by auto 
qed

lemma mia_solver_correct: \<open>mia_\<T>_solver_correct (int_vars_set II) (mia_\<T>_solver\<^sub>C c II) (preprocess_formula (int_vars_set II) F)\<close>
  using mia_\<T>_solver_sound mia_\<T>_solver_complete by (intro mia_\<T>_solver_correctI)

end