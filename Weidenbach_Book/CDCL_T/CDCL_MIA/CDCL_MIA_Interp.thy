theory CDCL_MIA_Interp
imports CDCL_MIA_Atoms CDCL_T.Theory_Models
begin

section \<open>MIA Interpretation\<close>

definition mia_models :: \<open>var set \<Rightarrow> ((nat \<Rightarrow> real) \<times> ('b \<Rightarrow> bool)) set\<close> where
  \<open>mia_models Is \<equiv> {(v, \<beta>). wf_integral v Is}\<close>

lemma mem_mia_models[simp]: \<open>(v, \<beta>) \<in> mia_models Is \<longleftrightarrow> wf_integral v Is\<close>
  by (simp add: mia_models_def)

interpretation mia: theory_models
  \<open>mia_models Is\<close>
  \<open>(\<lambda>(v, \<beta>) a. holds_atm v \<beta> a)\<close>
  for Is
  .

abbreviation mia_holds_lit :: \<open>(nat \<Rightarrow> real) \<Rightarrow> ('b \<Rightarrow> bool) \<Rightarrow> 'b mia_atom literal \<Rightarrow> bool\<close> where
  \<open>mia_holds_lit v \<beta> L \<equiv> mia.holds_lit (v, \<beta>) L\<close>

lemma lit_to_mf_correct: \<open>mia_holds_lit v \<beta> L \<longleftrightarrow> sat_mf_struct v \<beta> (lit_to_mf L)\<close>
  by (cases L; auto simp: lit_to_mf_def split: mia_atom.splits)

lemma mia_holds_lit_simps[simp]:
  \<open>mia_holds_lit v \<beta> (Pos a) = holds_atm v \<beta> a\<close>
  \<open>mia_holds_lit v \<beta> (Neg a) = (\<not> holds_atm v \<beta> a)\<close>
  by auto

lemma mia_holds_lit_of_simps[simp]:
  \<open>(mia_holds_lit v \<beta> (lit_of_arith_atom b c)) \<longleftrightarrow> (b \<longleftrightarrow> v \<Turnstile>\<^sub>c c)\<close>
  \<open>(mia_holds_lit v \<beta> (lit_of_bool_atom b x)) \<longleftrightarrow> (b \<longleftrightarrow> \<beta> x)\<close>
  by (cases b; auto)+

abbreviation mia_theory_consistency :: \<open>'b mia_atom literal set \<Rightarrow> var set \<Rightarrow> bool\<close> where
  \<open>mia_theory_consistency I Is \<equiv> mia.consistency Is I\<close>

abbreviation mia_theory_entails :: \<open>var set \<Rightarrow> 'b mia_atom clauses \<Rightarrow> bool\<close> where
  \<open>mia_theory_entails I N \<equiv> mia.entails I N\<close>

lemma mia_consistency_iff:
  \<open>mia.consistency Is I \<longleftrightarrow>
     (\<exists>v \<beta>. wf_integral v Is \<and> (\<forall>L \<in> I. mia_holds_lit v \<beta> L))\<close>
  by (auto simp: mia_models_def mia.theory_consistency_def)

lemma mia_entails_iff:
  \<open>mia.entails Is N \<longleftrightarrow>
     (\<forall>v \<beta>. wf_integral v Is \<longrightarrow> (\<forall>C \<in># N. \<exists>L \<in># C. mia_holds_lit v \<beta> L))\<close>
  by (auto simp: mia.theory_entails_def)

abbreviation mia_\<T>_solver_correct ::
  \<open>var set \<Rightarrow> ('b mia_atom literal list \<Rightarrow> 'b mia_atom literal list option) \<Rightarrow>
     'b mia_atom literal list list \<Rightarrow> bool\<close> where
  \<open>mia_\<T>_solver_correct Is \<T>_solver N \<equiv> mia.\<T>_solver_correct Is \<T>_solver N\<close>

lemmas mia_\<T>_solver_correctI = mia.\<T>_solver_correctI

lemma mia_satisfiable\<^sub>\<T>_iff_model:
  \<open>mia.satisfiable\<^sub>\<T> Is (set_mset N) \<longleftrightarrow>
     (\<exists>v \<beta>. wf_integral v Is \<and> (\<forall>C \<in># N. \<exists>L \<in># C. mia_holds_lit v \<beta> L))\<close>
  unfolding mia.satisfiable\<^sub>\<T>_iff_model by (auto simp: mia_models_def)

end