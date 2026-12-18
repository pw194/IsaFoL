theory CDCL_MIA_Abstraction
  imports CDCL_MIA_Preprocessing CDCL_MIA_Interp_Abs
begin


term set
term remdups
term atm_of
term index
term nth
term map_clause

subsection \<open>Renamings\<close>

definition atm_table :: \<open>'v literal list list \<Rightarrow> 'v list\<close> where
  \<open>atm_table N = remdups (concat (map (map atm_of) N))\<close>

lemma atm_table_atms_of: \<open>set (atm_table N) = atms_of_mm (clss_of N)\<close>
  by (auto simp: atm_table_def atms_of_ms_def)

definition rename_clause :: \<open>('v \<Rightarrow> 'w) \<Rightarrow> 'v literal list \<Rightarrow> 'w literal list\<close> where
  \<open>rename_clause \<rho> C = map (map_literal \<rho>) C\<close>

definition rename_clauses :: \<open>('v \<Rightarrow> 'w) \<Rightarrow> 'v literal list list \<Rightarrow> 'w literal list list\<close> where
  \<open>rename_clauses \<rho> N = map (rename_clause \<rho>) N\<close>

definition abstract :: \<open>'v literal list list \<Rightarrow> (nat literal list list \<times> ('v list))\<close> where
  \<open>abstract N = (let atms = atm_table N in (rename_clauses (index atms) N, atms))\<close>

lemma test1:
  assumes \<open>atms_of_s (set C) \<subseteq> set atms\<close>
  shows \<open>rename_clause (nth atms) (rename_clause (index atms) C) = C\<close>
  using assms sorry

lemma test2:
  assumes \<open>atms_of_mm (clss_of N) \<subseteq> set atms\<close>
  shows \<open>rename_clauses (nth atms) (rename_clauses (index atms) N) = N\<close>
  using assms sorry

subsection \<open>The \<T>_solver\<close>

definition mia_\<T>_solver_abs :: \<open>'c :: lira_solver_config \<Rightarrow> int_vars \<Rightarrow> (nat \<Rightarrow> var mia_atom) \<Rightarrow> nat literal list \<Rightarrow>
    ((nat \<Rightarrow> rat) \<times> (var \<Rightarrow> bool)) option\<close> where
  \<open>mia_\<T>_solver_abs c Is \<phi> Ms = mia_\<T>_solver c Is (map (\<B>2\<T> \<phi>) Ms)\<close>

definition mia_\<T>_solver_abs\<^sub>C :: \<open>'c :: lira_solver_config \<Rightarrow> int_vars \<Rightarrow> (nat \<Rightarrow> var mia_atom) \<Rightarrow>
    nat literal list \<Rightarrow> nat literal list option\<close> where
  \<open>mia_\<T>_solver_abs\<^sub>C c Is \<phi> Ms = (if Option.is_none (mia_\<T>_solver_abs c Is \<phi> Ms) then Some (filter (\<lambda>L. is_arith_lit (\<B>2\<T> \<phi> L)) Ms) else None)\<close>

(*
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


(*Idea
definition cdcl_mia :: \<open>'c :: lira_solver_config \<Rightarrow> var list \<Rightarrow> var mia_formula \<Rightarrow> ((nat \<Rightarrow> rat) \<times> (nat \<Rightarrow> bool)) option\<close> where
  \<open>cdcl_mia c Is F = (let II = int_vars_of_list Is;
                          I = int_vars_set II;
                          (N, \<phi>) = abstract (preprocess_formula I F) in
                          (let (M, _, _, E) = (run_cdcl\<^sub>\<T>_partial (mia_\<T>_solver\<^sub>C c II \<phi>) N);
                          Ms = map lit_of M
                            in (case E of 
                                  None \<Rightarrow> mia_\<T>_solver c II Ms \<phi> | 
                                  Some _ \<Rightarrow> None)))\<close>
*)
*)
end