theory CDCL_MIA_Abstraction
  imports CDCL_MIA_Preprocessing CDCL_MIA_Interp_Abs
begin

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

(*AI Helped to find the relevant map theorems*)
lemma rename_abstract:
  assumes \<open>(N', atms) = abstract N\<close>
  shows \<open>rename_clauses (nth atms) N' = N\<close>
proof -
  have H1: \<open>N' = rename_clauses (index (atm_table N)) N\<close> and
       H2: \<open>atms = atm_table N\<close>
    using assms by (auto simp: abstract_def Let_def)
  have lit: \<open>map_literal ((!) (atm_table N)) (map_literal (index (atm_table N)) L) = L\<close>
    if \<open>C \<in> set N\<close> and \<open>L \<in> set C\<close> for C L
  proof -
    have mem: \<open>atm_of L \<in> set (atm_table N)\<close>
      using that by (force simp: atm_table_def)
    then show ?thesis
      by (cases L) auto
  qed
  show ?thesis
    unfolding H1 H2 using lit
    by (auto simp: rename_clauses_def rename_clause_def intro!: map_idI)
qed

lemma atms_of_mm_renamed: \<open>\<phi> ` atms_of_mm (clss_of N) = atms_of_mm (clss_of (rename_clauses \<phi> N))\<close>
proof
  show \<open>\<phi> ` atms_of_mm (clss_of N) \<subseteq> atms_of_mm (clss_of (rename_clauses \<phi> N))\<close>
  proof
    fix x
    assume \<open>x \<in> \<phi> ` atms_of_mm (clss_of N)\<close> 
    then show \<open>x \<in> atms_of_mm (clss_of (rename_clauses \<phi> N))\<close>
      apply (auto simp add: rename_clauses_def rename_clause_def atms_of_ms_def atm_of_def)
      by (metis atm_of_def atms_of_add_mset image_mset_add_mset insertI1 literal.map_sel(1,2) mset_add set_mset_mset)
  qed
next
  show \<open>atms_of_mm (clss_of (rename_clauses \<phi> N)) \<subseteq> \<phi> ` atms_of_mm (clss_of N)\<close>
  proof
    fix x
    assume \<open>x \<in> atms_of_mm (clss_of (rename_clauses \<phi> N))\<close>
    then show \<open>x \<in> \<phi> ` atms_of_mm (clss_of N)\<close>
      apply (auto simp: rename_clauses_def rename_clause_def image_image atms_of_ms_def atms_of_def atm_of_def)
      subgoal for xa xaa
        by (cases xaa) force+
      done
  qed
qed

lemma inj_on_abstract:
  assumes \<open>(N', atms) = abstract N\<close>
  shows \<open>inj_on (nth atms) (atms_of_mm (clss_of N'))\<close>
proof -
  have H1: \<open>N' = rename_clauses (index (atm_table N)) N\<close> and
       H2: \<open>atms = atm_table N\<close>
    using assms by (auto simp: abstract_def Let_def)
  have dis: \<open>distinct (atm_table N)\<close>
    by (auto simp: atm_table_def)
  have len: \<open>\<forall>i\<in>atms_of_mm (clss_of N'). i < length (atm_table N)\<close>
  proof
    fix i
    assume \<open>i \<in> atms_of_mm (clss_of N')\<close>
    then obtain a where a_in: \<open>a \<in> atms_of_mm (clss_of N)\<close> and idx: \<open>i = index atms a\<close>
      unfolding H1 atms_of_mm_renamed[symmetric] H2 by auto
    show \<open>i < length (atm_table N)\<close>
      using a_in unfolding idx H2
      by (auto simp: atm_table_atms_of index_less_size_conv)  
  qed
  show ?thesis unfolding H2
    by (rule inj_on_nth[OF dis len])
qed

lemma no_EQ_renamed_trail:
  assumes ren: \<open>rename_clauses \<phi> N = preprocess_formula (int_vars_set II) F\<close> and
         atms: \<open>atm_of ` set Ms \<subseteq> atms_of_mm (clss_of N)\<close>
  shows \<open>\<forall>L\<in>set Ms. \<not> is_EQ_lit (\<B>2\<T> \<phi> L)\<close>
proof (rule ccontr)
  have no_EQ_atms: \<open>\<forall>a \<in> (atms_of_mm (clss_of (rename_clauses \<phi> N))). \<not> is_EQ_atom a\<close>
    using no_EQ_preprocess_formula_atom ren by auto
  assume \<open>\<not> (\<forall>L\<in>set Ms. \<not> is_EQ_lit (\<B>2\<T> \<phi> L))\<close>
    then obtain L where in_ms: \<open>L \<in> set Ms\<close> and is_EQ: \<open>is_EQ_lit (\<B>2\<T> \<phi> L)\<close>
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

lemma consistent_renamed_trail:
  assumes inj: \<open>inj_on \<phi> (atms_of_mm (clss_of N))\<close> and
         atms: \<open>atm_of ` set Ms \<subseteq> atms_of_mm (clss_of N)\<close> and
         cons: \<open>consistent_interp (set Ms)\<close>
  shows \<open>consistent_interp (set (map (\<B>2\<T> \<phi>) Ms))\<close>
  unfolding consistent_interp_def
proof (rule ccontr)
  assume \<open>\<not> (\<forall>L. \<not> (L \<in> set (map (\<B>2\<T> \<phi>) Ms) \<and> - L \<in> set (map (\<B>2\<T> \<phi>) Ms)))\<close>
  then obtain L where L1: \<open>L \<in> set (map (\<B>2\<T> \<phi>) Ms)\<close> and L2: \<open>- L \<in> set (map (\<B>2\<T> \<phi>) Ms)\<close>
    by blast
  then obtain a where pos: \<open>Pos a \<in> set (map (\<B>2\<T> \<phi>) Ms)\<close> and
                      neg: \<open>Neg a \<in> set (map (\<B>2\<T> \<phi>) Ms)\<close>
    by (metis literal.exhaust uminus_Neg uminus_Pos)
  then obtain b where \<open>\<phi> b = a\<close> and \<open>Pos b \<in> set Ms\<close> and \<open>Neg b \<in> set Ms\<close>
    using inj atms
    using assms(3)
    by (smt (cvc5, interleave) atm_of_eq_atm_of consistent_interp_def image_iff image_set 
          image_subset_iff inj_on_contraD literal.discI(1,2) literal.map_disc_iff 
          literal.map_sel(1,2) literal.sel(1,2) set_mset_mset)
  then show \<open>False\<close>
    using cons by (auto simp: consistent_interp_def)
qed

subsection \<open>The \<T>_solver\<close>

definition mia_\<T>_solver_abs :: \<open>'c :: lira_solver_config \<Rightarrow> int_vars \<Rightarrow> (nat \<Rightarrow> var mia_atom) \<Rightarrow> nat literal list \<Rightarrow>
    ((nat \<Rightarrow> rat) \<times> (var \<Rightarrow> bool)) option\<close> where
  \<open>mia_\<T>_solver_abs c Is \<phi> Ms = mia_\<T>_solver c Is (map (\<B>2\<T> \<phi>) Ms)\<close>

definition mia_\<T>_solver_abs\<^sub>C :: \<open>'c :: lira_solver_config \<Rightarrow> int_vars \<Rightarrow> (nat \<Rightarrow> var mia_atom) \<Rightarrow>
    nat literal list \<Rightarrow> nat literal list option\<close> where
  \<open>mia_\<T>_solver_abs\<^sub>C c Is \<phi> Ms = (if Option.is_none (mia_\<T>_solver_abs c Is \<phi> Ms) then Some (filter (\<lambda>L. is_arith_lit (\<B>2\<T> \<phi> L)) Ms) else None)\<close>

lemma mia_\<T>_solver_abs_sound:
  assumes some: \<open>mia_\<T>_solver_abs c II \<phi> Ms = Some (v, \<beta>)\<close> and
          cons: \<open>consistent_interp (set (map (\<B>2\<T> \<phi>) Ms))\<close> and
         no_EQ: \<open>\<forall>L \<in> set Ms. \<not> is_EQ_lit (\<B>2\<T> \<phi> L)\<close>
        shows \<open>wf_integral (of_rat_val v) (int_vars_set II)\<close> and
              \<open>\<forall>L \<in> set Ms. holds_lit (of_rat_val v) \<beta> (\<B>2\<T> \<phi> L)\<close>
proof -
  have \<open>wf_integral (of_rat_val v) (int_vars_set II)\<close> and \<open>\<forall>L\<in>set (map (\<B>2\<T> \<phi>) Ms). holds_lit (of_rat_val v) \<beta> L\<close>
    using mia_\<T>_solver_sound[of c II \<open>(map (\<B>2\<T> \<phi>) Ms)\<close> v \<beta>] some cons no_EQ by (auto simp: mia_\<T>_solver_abs_def)
  then show \<open>wf_integral (of_rat_val v) (int_vars_set II)\<close> and
            \<open>\<forall>L \<in> set Ms. holds_lit (of_rat_val v) \<beta> (\<B>2\<T> \<phi> L)\<close>
    by auto
qed

lemma mia_\<T>_solver_abs_complete:
  assumes none: \<open>mia_\<T>_solver_abs c II \<phi> Ms = None\<close> and 
         no_EQ: \<open>\<forall>L \<in> set Ms. \<not> is_EQ_lit (\<B>2\<T> \<phi> L)\<close>
       shows \<open>\<not> theory_consistency_mia_abs (set Ms) (Ctx (int_vars_set II) \<phi>)\<close>
proof -
  have H: \<open>mia_\<T>_solver c II (map (\<B>2\<T> \<phi>) Ms) = None\<close>
    using none by (auto simp: mia_\<T>_solver_abs_def)
  have \<open>\<not> theory_consistency_mia (set (map (\<B>2\<T> \<phi>) Ms)) (int_vars_set II)\<close>
    using mia_\<T>_solver_complete[of c II \<open>(map (\<B>2\<T> \<phi>) Ms)\<close>] none no_EQ by (auto simp: mia_\<T>_solver_abs_def)
  then show ?thesis
    by (auto simp: theory_consistency_mia_abs_def)
qed

lemma mia_solver_abs_correct:
  assumes ren: \<open>(rename_clauses \<phi> N) = (preprocess_formula (int_vars_set II) F)\<close> and
          inj: \<open>inj_on \<phi> (atms_of_mm (clss_of N))\<close>
  shows \<open>theory_context.\<T>_solver_correct theory_entails_clauses_mia_abs theory_consistency_mia_abs 
  (Ctx (int_vars_set II) \<phi>) (mia_\<T>_solver_abs\<^sub>C c II \<phi>) N\<close>
proof (intro theory_context.\<T>_solver_correctI[OF theory_context_mia_abs])
  fix Ms
  assume cons: \<open>consistent_interp (set Ms)\<close> and
         atms: \<open>atm_of ` set Ms = atms_of_mm (clss_of N)\<close> and 
         none: \<open>mia_\<T>_solver_abs\<^sub>C c II \<phi> Ms = None\<close>
  have cons_img: \<open>consistent_interp (set (map (\<B>2\<T> \<phi>) Ms))\<close>
    using consistent_renamed_trail atms inj cons by blast
  have no_EQ_img: \<open>\<forall>L\<in>set Ms. \<not> is_EQ_lit (\<B>2\<T> \<phi> L)\<close>
    using atms no_EQ_renamed_trail using assms(1) by blast 
  obtain v \<beta> where some: \<open>mia_\<T>_solver_abs c II \<phi> Ms = Some (v, \<beta>)\<close>
    using none by (auto simp: mia_\<T>_solver_abs\<^sub>C_def Option.is_none_def split: if_splits)
  then have integral: \<open>wf_integral (of_rat_val v) (int_vars_set II)\<close> and 
            all: \<open>\<forall>L\<in>set Ms. holds_lit (of_rat_val v) \<beta> (\<B>2\<T> \<phi> L)\<close>
    using mia_\<T>_solver_abs_sound[of c II \<phi> Ms] cons_img no_EQ_img by auto 
  show \<open>theory_consistency_mia_abs (set Ms) (Ctx (int_vars_set II) \<phi>)\<close>
    unfolding theory_consistency_mia_abs_def theory_consistency_mia_def
    using integral all
    by auto 
next
  fix Ms \<eta>
  assume cons: \<open>consistent_interp (set Ms)\<close> and
         atms: \<open>atm_of ` set Ms \<subseteq> atms_of_mm (clss_of N)\<close> and
         some: \<open>mia_\<T>_solver_abs\<^sub>C c II \<phi> Ms = Some \<eta>\<close>
  have sub: \<open>set \<eta> \<subseteq> set Ms\<close> (is \<open>?A\<close>)
    using some unfolding mia_\<T>_solver_abs\<^sub>C_def 
    by (auto split: if_splits)
  have filter_img: \<open>map (\<B>2\<T> \<phi>) (filter (\<lambda>L. is_arith_lit (\<B>2\<T> \<phi> L)) Ms) =
                    filter is_arith_lit (map (\<B>2\<T> \<phi>) Ms)\<close>
    by (simp add: filter_map comp_def)
  have none: \<open>mia_\<T>_solver_abs c II \<phi> \<eta> = None\<close>
    using some by (auto simp: mia_\<T>_solver_abs\<^sub>C_def 
                                 mia_\<T>_solver_abs_def 
                                 mia_\<T>_solver_def Option.is_none_def 
                                 constraint_list_of_filter_arith 
                                 filter_img split: if_splits)  
  have no_EQ_img: \<open>\<forall>L\<in>set Ms. \<not> is_EQ_lit (\<B>2\<T> \<phi> L)\<close>
    using atms no_EQ_renamed_trail assms by blast
  then have no_EQ_img': \<open>\<forall>L\<in>set \<eta>. \<not> is_EQ_lit (\<B>2\<T> \<phi> L)\<close>
    using sub by auto
  have inc: \<open>\<not> theory_consistency_mia_abs (set \<eta>) (Ctx (int_vars_set II) \<phi>)\<close> (is \<open>?B\<close>)
    by (rule mia_\<T>_solver_abs_complete[OF none no_EQ_img'])
  then have inc': \<open>\<not> theory_consistency_mia (\<B>2\<T> (\<phi>_of (Ctx (int_vars_set II) \<phi>)) ` set \<eta>) (ints (Ctx (int_vars_set II) \<phi>))\<close>
    by (auto simp: theory_consistency_mia_abs_def)
  have tent: \<open>theory_entails_clauses_mia_abs (Ctx (int_vars_set II) \<phi>) {#mset (remdups (map uminus \<eta>))#}\<close> (is \<open>?C\<close>)
    using theory_inconsistent_negation_valid[OF inc'] unfolding theory_entails_clauses_mia_abs_def apply auto
    by (metis (no_types, lifting) B2T_uminus image_cong image_image set_image_mset set_mset_mset set_mset_remdups_mset) 
  show \<open>?A \<and> ?B \<and> ?C\<close>
    using sub tent inc by auto
qed

(*Example*)
(*(x\<^sub>0 = 2 \<or> x\<^sub>0 = 3) \<and> (A \<or> B)*)
value \<open>abstract ([[Pos (ArithAtom (EQ (lp_monom 1 0) 2)), Pos (ArithAtom (EQ (lp_monom 1 0) 3))], [Pos (BoolAtom 0), Pos (BoolAtom 1)]]::(nat mia_atom literal list list))\<close>

end