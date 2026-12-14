theory LocaleVersions
  imports CDCL_T.Theory_Intf
begin

section \<open>The original baseline locale\<close>

text
\<open>
  Here I test whether the \<open>theory_model_found_or_conflict\<close> assumption can be simplified by
  just asking of a finite \<open>I\<close> and dropping the clauses \<open>N\<close>. We do this by giving two versions
  of the locale and show that they are the same.
\<close>
locale theory_problem =
  fixes
    theory_entails_set :: \<open>'a \<Rightarrow> 'v clauses \<Rightarrow> bool\<close> (infix \<open>\<Turnstile>\<^sub>\<T>\<^sub>s\<close> 90) and
    theory_entails :: \<open>'v literal set \<Rightarrow> 'a \<Rightarrow> bool\<close> (infix \<open>\<Turnstile>\<^sub>\<T>\<close> 90)
  assumes
    entail_mono: \<open>N \<Turnstile>\<^sub>\<T>\<^sub>s N' \<Longrightarrow> N \<Turnstile>\<^sub>\<T>\<^sub>s {#C#} \<Longrightarrow> N \<Turnstile>\<^sub>\<T>\<^sub>s add_mset C N'\<close> and
    theory_model_found_or_conflict': \<open>consistent_interp I \<Longrightarrow> atm_of ` I = atms_of_mm N' \<Longrightarrow> I \<Turnstile>sm N' \<Longrightarrow>
      I \<Turnstile>\<^sub>\<T> N \<or> (\<exists>C. I \<Turnstile>s CNot C \<and> N \<Turnstile>\<^sub>\<T>\<^sub>s {#C#} \<and> C \<in> simple_clss (atm_of ` I))\<close>and
    theory_model_model_sat: \<open>consistent_interp I \<Longrightarrow> atm_of ` I = atms_of_mm N' \<Longrightarrow> N \<Turnstile>\<^sub>\<T>\<^sub>s N' \<Longrightarrow>
      I \<Turnstile>\<^sub>\<T> N \<Longrightarrow> satisfiable (set_mset N')\<close>
begin
lemma
  theory_model_found_or_conflict: \<open>consistent_interp I \<Longrightarrow> atm_of ` I = atms_of_mm N' \<Longrightarrow> I \<Turnstile>sm N' \<Longrightarrow>
      I \<Turnstile>\<^sub>\<T> N \<or> (\<exists>C. I \<Turnstile>s CNot C \<and> N \<Turnstile>\<^sub>\<T>\<^sub>s {#C#} \<and> atms_of C \<subseteq> atm_of ` I \<and> C \<in> simple_clss (atm_of ` I))\<close>
  using theory_model_found_or_conflict' unfolding simple_clss_def by auto

lemma finite_assm: 
  assumes cons: \<open>consistent_interp I\<close> and
           fin: \<open>finite I\<close> 
  shows \<open>I \<Turnstile>\<^sub>\<T> N \<or> (\<exists>C. I \<Turnstile>s CNot C \<and> N \<Turnstile>\<^sub>\<T>\<^sub>s {#C#} \<and> atms_of C \<subseteq> atm_of ` I \<and> C \<in> simple_clss (atm_of ` I))\<close>
proof -
  let ?N = \<open>mset_set ((\<lambda>L. {# L #}) ` I)\<close>
  have atms: \<open>atm_of ` I = atms_of_mm ?N\<close>
    by (auto simp: atms_of_ms_def; use fin in force)
  have sat: \<open>I \<Turnstile>sm ?N\<close> 
    using fin by (simp add: true_clss_def) 
  show ?thesis 
    by (rule theory_model_found_or_conflict[OF cons atms sat])
qed
end

locale theory_problem_fin =
  fixes
    theory_entails_set :: \<open>'a \<Rightarrow> 'v clauses \<Rightarrow> bool\<close> (infix \<open>\<Turnstile>\<^sub>\<T>\<^sub>s\<close> 90) and
    theory_entails :: \<open>'v literal set \<Rightarrow> 'a \<Rightarrow> bool\<close> (infix \<open>\<Turnstile>\<^sub>\<T>\<close> 90)
  assumes
    entail_mono: \<open>N \<Turnstile>\<^sub>\<T>\<^sub>s N' \<Longrightarrow> N \<Turnstile>\<^sub>\<T>\<^sub>s {#C#} \<Longrightarrow> N \<Turnstile>\<^sub>\<T>\<^sub>s add_mset C N'\<close> and
    theory_model_found_or_conflict: \<open>consistent_interp I \<Longrightarrow> finite I \<Longrightarrow>
      I \<Turnstile>\<^sub>\<T> N \<or> (\<exists>C. I \<Turnstile>s CNot C \<and> N \<Turnstile>\<^sub>\<T>\<^sub>s {#C#} \<and> atms_of C \<subseteq> atm_of ` I \<and> C \<in> simple_clss (atm_of ` I))\<close>and
    theory_model_model_sat: \<open>consistent_interp I \<Longrightarrow> atm_of ` I = atms_of_mm N' \<Longrightarrow> N \<Turnstile>\<^sub>\<T>\<^sub>s N' \<Longrightarrow>
      I \<Turnstile>\<^sub>\<T> N \<Longrightarrow> satisfiable (set_mset N')\<close>
begin
find_theorems \<open>_ \<Longrightarrow> finite _\<close>

lemma clause_assm:
  assumes cons: \<open>consistent_interp I\<close> and 
          atms: \<open>atm_of ` I = atms_of_mm N'\<close> and 
           sat: \<open>I \<Turnstile>sm N'\<close>
         shows \<open>I \<Turnstile>\<^sub>\<T> N \<or> (\<exists>C. I \<Turnstile>s CNot C \<and> N \<Turnstile>\<^sub>\<T>\<^sub>s {#C#} \<and> atms_of C \<subseteq> atm_of ` I \<and> C \<in> simple_clss (atm_of ` I))\<close>
proof -
  have \<open>finite (atms_of_mm N')\<close>
    by auto
  then have \<open>finite (atm_of ` I)\<close>
    using atms by auto
  then have S: \<open>finite (Pos ` (atm_of ` I) \<union> Neg ` (atm_of ` I))\<close>
    by auto
  then have \<open>I \<subseteq> Pos ` atm_of ` I \<union> Neg ` atm_of ` I\<close>
    by (auto; metis imageI literal.exhaust_sel) 
  then have fin: \<open>finite I\<close> 
    using S finite_subset by auto
  show ?thesis by (rule theory_model_found_or_conflict[OF cons fin])
qed



end

sublocale theory_problem \<subseteq> theory_problem_fin
  by unfold_locales (use entail_mono finite_assm theory_model_model_sat in metis)+

sublocale theory_problem_fin \<subseteq> theory_problem
  by unfold_locales (use entail_mono clause_assm theory_model_model_sat in metis)+


text \<open>Showing that they are equal\<close>
term \<open>theory_problem\<close>
term \<open>theory_problem_fin\<close>

lemma \<open>theory_problem theory_entails_set theory_entails 
          \<longleftrightarrow> theory_problem_fin theory_entails_set theory_entails\<close> (is \<open>?A \<longleftrightarrow> ?B\<close>)
proof
  assume \<open>?A\<close>
  then show \<open>?B\<close>
    apply unfold_locales
    subgoal for N N' C by (simp add: theory_problem.entail_mono) 
    subgoal for I N by (simp add: theory_problem.finite_assm) 
    subgoal for I N' N by (simp add: theory_problem.theory_model_model_sat) 
    done
next
  assume \<open>?B\<close>
  then show \<open>?A\<close>
    apply unfold_locales
    subgoal for N N' C by (simp add: theory_problem_fin.entail_mono) 
    subgoal for I N by (metis (no_types, lifting) theory_problem_fin.clause_assm) 
    subgoal for I N' N by (simp add: theory_problem_fin.theory_model_model_sat) 
    done
qed

end