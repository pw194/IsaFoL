theory CDCL_MIA_Abstraction
  imports CDCL_MIA_Preprocessing CDCL_T.Theory_Abstraction
begin

text 
\<open>
  This file provides a concrete example propositional abstraction. It's very inefficient
  and the most basic thing that came to my mind but it shows how we can abstract all our
  MIA atoms with nats.
\<close>

subsection \<open>Renamings\<close>

definition atm_table :: \<open>'v literal list list \<Rightarrow> 'v list\<close> where
  \<open>atm_table N = remdups (concat (map (map atm_of) N))\<close>

lemma atm_table_atms_of: \<open>set (atm_table N) = atms_of_mm (clss_of N)\<close>
  by (auto simp: atm_table_def atms_of_ms_def)

lemma no_EQ_renamed_trail:
  assumes ren: \<open>rename_clauses \<phi> N = preprocess_formula (int_vars_set II) F\<close> and
         atms: \<open>atm_of ` set Ms \<subseteq> atms_of_mm (clss_of N)\<close>
  shows \<open>\<forall>L\<in>set Ms. \<not> is_EQ_lit (map_literal \<phi> L)\<close>
proof (rule ccontr)
  have no_EQ_atms: \<open>\<forall>a \<in> (atms_of_mm (clss_of (rename_clauses \<phi> N))). \<not> is_EQ_atom a\<close>
    using no_EQ_preprocess_formula_atom ren by auto
  assume \<open>\<not> (\<forall>L\<in>set Ms. \<not> is_EQ_lit (map_literal \<phi> L))\<close>
    then obtain L where in_ms: \<open>L \<in> set Ms\<close> and is_EQ: \<open>is_EQ_lit (map_literal \<phi> L)\<close>
      by auto
    have a_in: \<open>atm_of L \<in> atms_of_mm (clss_of N)\<close>
      using in_ms atms by (auto simp: atms_of_def lits_of_def)
    have is_eq_atm: \<open>is_EQ_atom (\<phi> (atm_of L))\<close>
      using is_EQ by (cases L) (auto simp: is_EQ_lit_def)
    then have fals: \<open>(\<phi> (atm_of L)) \<in> atms_of_mm (clss_of (rename_clauses \<phi> N))\<close>
      using a_in by (metis imageI atms_of_mm_renamed)
    show \<open>False\<close>
      using fals no_EQ_atms is_eq_atm by auto
  qed

definition abstract :: \<open>'v literal list list \<Rightarrow> (nat literal list list \<times> ('v list))\<close> where
  \<open>abstract N = (let atms = atm_table N in (rename_clauses (index atms) N, atms))\<close>

interpretation list_abs: propositional_abstraction
  \<open>set (atm_table N)\<close>
  \<open>nth (atm_table N)\<close>
  \<open>index (atm_table N)\<close> for N
  by unfold_locales simp

lemma rename_abstract:
  assumes \<open>(N', atms) = abstract N\<close>
  shows \<open>rename_clauses (nth atms) N' = N\<close>
  using assms unfolding abstract_def using list_abs.rename_abstract[of N N]
  by (auto simp: Let_def atm_table_atms_of)

lemma inj_on_abstract:
  assumes \<open>(N', atms) = abstract N\<close>
  shows \<open>inj_on (nth atms) (atms_of_mm (clss_of N'))\<close>
  using assms unfolding abstract_def using list_abs.inj_on_abstract[of N N]
  by (auto simp: Let_def atm_table_atms_of)

subsection \<open>The \<T>_solver\<close>

definition mia_\<T>_solver_abs :: \<open>'c :: lira_solver_config \<Rightarrow> int_vars \<Rightarrow> (nat \<Rightarrow> var mia_atom) \<Rightarrow> nat literal list \<Rightarrow>
    ((nat \<Rightarrow> rat) \<times> (var \<Rightarrow> bool)) option\<close> where
  \<open>mia_\<T>_solver_abs c Is \<phi> Ms = mia_\<T>_solver c Is (map (map_literal \<phi>) Ms)\<close>

definition mia_\<T>_solver_abs\<^sub>C :: \<open>'c :: lira_solver_config \<Rightarrow> int_vars \<Rightarrow> (nat \<Rightarrow> var mia_atom) \<Rightarrow>
    nat literal list \<Rightarrow> nat literal list option\<close> where
  \<open>mia_\<T>_solver_abs\<^sub>C c Is \<phi> Ms = (if Option.is_none (mia_\<T>_solver_abs c Is \<phi> Ms) then Some (filter (\<lambda>L. is_arith_lit (map_literal \<phi> L)) Ms) else None)\<close>

interpretation mia_abs: theory_abstraction
  \<open>mia_models Is\<close> 
  \<open>(\<lambda>(v, \<beta>) a. holds_atm v \<beta> a)\<close> 
  \<phi>
  for Is and \<phi> :: \<open>nat \<Rightarrow> var mia_atom\<close> 
  .

lemma mia_\<T>_solver_abs_sound:
  assumes some: \<open>mia_\<T>_solver_abs c II \<phi> Ms = Some (v, \<beta>)\<close> and
          cons: \<open>consistent_interp (set (map (map_literal \<phi>) Ms))\<close> and
         no_EQ: \<open>\<forall>L \<in> set Ms. \<not> is_EQ_lit (map_literal \<phi> L)\<close>
        shows \<open>wf_integral (of_rat_val v) (int_vars_set II)\<close> and
              \<open>\<forall>L \<in> set Ms. mia_holds_lit (of_rat_val v) \<beta> (map_literal \<phi> L)\<close>
proof -
  have \<open>wf_integral (of_rat_val v) (int_vars_set II)\<close> and 
       \<open>\<forall>L\<in>set (map (map_literal \<phi>) Ms). mia_holds_lit (of_rat_val v) \<beta> L\<close>
    using mia_\<T>_solver_some[of c II \<open>(map (map_literal \<phi>) Ms)\<close> v \<beta>] some cons no_EQ 
    by (auto simp: mia_\<T>_solver_abs_def)
  then show \<open>wf_integral (of_rat_val v) (int_vars_set II)\<close> and
            \<open>\<forall>L \<in> set Ms. mia_holds_lit (of_rat_val v) \<beta> (map_literal \<phi> L)\<close>
    by auto
qed

lemma mia_\<T>_solver_abs_complete:
  assumes none: \<open>mia_\<T>_solver_abs c II \<phi> Ms = None\<close> and
         no_EQ: \<open>\<forall>L \<in> set Ms. \<not> is_EQ_lit (map_literal \<phi> L)\<close>
  shows \<open>\<not> mia_abs.abs.consistency (int_vars_set II) \<phi> (set Ms)\<close>
proof -
  have \<open>\<not> mia_theory_consistency (set (map (map_literal \<phi>) Ms)) (int_vars_set II)\<close>
    using mia_\<T>_solver_none[of c II \<open>map (map_literal \<phi>) Ms\<close>] none no_EQ
    by (auto simp: mia_\<T>_solver_abs_def)
  then show ?thesis
    by (simp add: mia_abs.abs_consistency_iff)
qed

abbreviation mia_\<T>_solver_correct_abs where
  \<open>mia_\<T>_solver_correct_abs Is \<phi> \<T>_solver N \<equiv>
     mia_abs.abs.\<T>_solver_correct \<phi> Is \<T>_solver N\<close>

lemma mia_solver_abs_correct:
  assumes ren: \<open>rename_clauses \<phi> N = preprocess_formula (int_vars_set II) F\<close> and
          inj: \<open>inj_on \<phi> (atms_of_mm (clss_of N))\<close>
        shows \<open>mia_\<T>_solver_correct_abs (int_vars_set II) \<phi> (mia_\<T>_solver_abs\<^sub>C c II \<phi>) N\<close>
proof (rule mia_abs.abs_\<T>_solver_correct[where \<T>_solver = \<open>mia_\<T>_solver\<^sub>C c II\<close>])
  show \<open>mia_\<T>_solver_correct (int_vars_set II) (mia_\<T>_solver\<^sub>C c II) (rename_clauses \<phi> N)\<close>
    using mia_solver_correct ren by auto
next
  show \<open>inj_on \<phi> (atms_of_mm (clss_of N))\<close>
    using inj by auto
next
  fix Ms \<eta>
  assume \<open>mia_\<T>_solver_abs\<^sub>C c II \<phi> Ms = Some \<eta>\<close>  
  then show \<open>set \<eta> \<subseteq> set Ms\<close>
    apply (auto simp: mia_\<T>_solver_abs\<^sub>C_def)
    by (metis basic_trans_rules(31) filter_is_subset option.discI option.inject)
next
  fix Ms
  assume \<open>mia_\<T>_solver_abs\<^sub>C c II \<phi> Ms = None\<close>
  then show \<open>mia_\<T>_solver\<^sub>C c II (map (map_literal \<phi>) Ms) = None\<close>
    by (metis mia_\<T>_solver\<^sub>C_def mia_\<T>_solver_abs\<^sub>C_def mia_\<T>_solver_abs_def option.simps(3))
next
  fix Ms \<eta>
  assume \<open>mia_\<T>_solver_abs\<^sub>C c II \<phi> Ms = Some \<eta>\<close>
  then show \<open>mia_\<T>_solver\<^sub>C c II (map (map_literal \<phi>) Ms) = Some (map (map_literal \<phi>) \<eta>)\<close>
    unfolding mia_\<T>_solver_abs\<^sub>C_def mia_\<T>_solver\<^sub>C_def mia_\<T>_solver_abs_def mia_\<T>_solver_def 
    by (auto simp: comp_def filter_map split: if_splits option.splits) (*AI closed this *)
qed

end