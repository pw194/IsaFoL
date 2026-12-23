theory CDCL_MIA_Interp
  imports CDCL_MIA_Atoms CDCL_T.Theory_Models
begin


interpretation mia: theory_models
  \<open>{(v, \<beta>). wf_integral v Is}\<close>
  \<open>(\<lambda>(v, \<beta>) a. holds_atm v \<beta> a)\<close>
  for Is
  .

abbreviation holds_lit where
  \<open>holds_lit v \<beta> L \<equiv> mia.holds_lit (v, \<beta>) L\<close>

abbreviation mia_consistent (infix \<open>\<Turnstile>\<^sub>M\<^sub>I\<^sub>A\<close> 50) where
  \<open>I \<Turnstile>\<^sub>M\<^sub>I\<^sub>A Is \<equiv> mia.consistency Is I\<close>

abbreviation mia_entails (infix \<open>\<Turnstile>\<^sub>M\<^sub>I\<^sub>A\<^sub>s\<close> 50) where
  \<open>Is \<Turnstile>\<^sub>M\<^sub>I\<^sub>A\<^sub>s N \<equiv> mia.entails Is N\<close>

lemma holds_lit_of_simps[simp]:
  \<open>mia.holds_lit (v, \<beta>) (lit_of_arith_atom b c) \<longleftrightarrow> (b \<longleftrightarrow> v \<Turnstile>\<^sub>c c)\<close>
  \<open>mia.holds_lit (v, \<beta>) (lit_of_bool_atom b x) \<longleftrightarrow> (b \<longleftrightarrow> \<beta> x)\<close>
  by (cases b; auto)+

lemma lit_to_mf_correct:
  \<open>mia.holds_lit (v, \<beta>) L \<longleftrightarrow> sat_mf_struct v \<beta> (lit_to_mf L)\<close>
  by (cases L; auto simp: lit_to_mf_def split: mia_atom.splits)


(*      
interpretation mia: theory_models    
  \<open>{(v, \<beta>). wf_integral v Is}\<close>
  \<open>(\<lambda>(v, \<beta>) a. holds_atm v \<beta> (\<phi> a))\<close>
  .
*)

end