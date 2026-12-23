theory DPLL_T_Implementation
imports CDCL.DPLL_W_Implementation CDCL.DPLL_CDCL_W_Implementation DPLL_T
begin

section \<open>Simple Implementation of DPLL(\<T>)\<close>
text \<open>Follows the development in \<^file>\<open>../CDCL/DPLL_W_Implementation.thy\<close>\<close>

subsection \<open>The step function\<close>
text 
\<open>
  The DPLL(\<T>) step function first performs the \<^term>\<open>dpll\<^sub>W\<close> step function \<^term>\<open>DPLL_step\<close>.
  Once normal DPLL can not take a step anymore, we ask the theory. Since this also implies that
  we find ourselves in a \<^term>\<open>conclusive_dpll\<^sub>W_state\<close>, it could be that we are in the UNSAT case
  and the final theory check is slightly wasted effort.
\<close>

definition do_dpll\<^sub>\<T>_step :: \<open>'v solver\<^sub>\<T> \<Rightarrow> 'v dpll\<^sub>W_ann_lits \<times> 'v literal list list 
  \<Rightarrow> 'v dpll\<^sub>W_ann_lits \<times> 'v literal list list\<close> where
\<open>do_dpll\<^sub>\<T>_step \<T>_solver = (\<lambda>(Ms, N). 
  (let (Ms', _) = (DPLL_step (Ms, N))
   in (if Ms' = Ms
       then (case \<T>_solver (map lit_of Ms) of
               None \<Rightarrow> (Ms, N) |
               Some _ \<Rightarrow> (case backtrack_split Ms of
                            (_, L # M) \<Rightarrow> (Propagated (- (lit_of L)) () # M, N) |
                            (_, _) \<Rightarrow> (Ms, N)))
       else (Ms', N))))\<close>

lemma snd_do_dpll\<^sub>\<T>_step[simp]: \<open>snd (do_dpll\<^sub>\<T>_step \<T>_solver (Ms, N)) = N\<close>
  by (simp add: do_dpll\<^sub>\<T>_step_def snd_DPLL_step[of Ms N] split_beta list.case_eq_if split: option.splits)

subsection \<open>The main loop\<close>
text \<open>Other than \<^term>\<open>DPLL_tot\<close> we use a partial_function instead of a combination of a typedef, 
      the function keyword, and an explicit termination argument. This means we do not explicitly 
      prove termination but rely on a well-foundedness argument and well-founded induction. This is
      because our typedef can not depend on a locale parameter.\<close>

partial_function (tailrec) dpll\<^sub>\<T>_partial ::
\<open>'v solver\<^sub>\<T> \<Rightarrow> 'v dpll\<^sub>W_ann_lits \<times> 'v literal list list \<Rightarrow> 'v dpll\<^sub>W_ann_lits \<times> 'v literal list list\<close> where
\<open>dpll\<^sub>\<T>_partial \<T>_solver S =
  (let S' = do_dpll\<^sub>\<T>_step \<T>_solver S in if S' = S then S else dpll\<^sub>\<T>_partial \<T>_solver S')\<close>

declare dpll\<^sub>\<T>_partial.simps[code]

subsection \<open>The main lemmas\<close>
text 
\<open>
  The path to the main theorem contains several steps:
    1. The step implementation corresponds to an abstract step
    2. A concrete stuck state is conclusive on the abstract side
    3. Any reachable state that satisfies the invariant reaches a fixpoint
    4. The main soundness theorem
\<close>
locale dpll\<^sub>\<T>_impl =   
  dpll\<^sub>\<T> theory_entails_clauses theory_consistency P
  for
    theory_entails_clauses :: \<open>'p \<Rightarrow> 'v clauses \<Rightarrow> bool\<close> (infix \<open>\<Turnstile>\<^sub>\<T>\<^sub>s\<close> 50) and
    theory_consistency :: \<open>'v literal set \<Rightarrow> 'p \<Rightarrow> bool\<close> (infix \<open>\<Turnstile>\<^sub>\<T>\<close> 50) and
    P :: \<open>'p\<close>
begin

lemma do_dpll\<^sub>\<T>_step_is_a_dpll\<^sub>\<T>_step:
  assumes inv: \<open>dpll\<^sub>W_all_inv (state\<^sub>\<T> (toS' (Ms, N)))\<close> and 
         step: \<open>do_dpll\<^sub>\<T>_step \<T>_solver (Ms, N) = (Ms', N')\<close> and 
          neq: \<open>(Ms, N) \<noteq> (Ms', N')\<close> and 
       solver: \<open>\<T>_solver_correct \<T>_solver N\<close>
  shows \<open>dpll\<^sub>\<T> (toS' (Ms, N)) (toS' (Ms', N'))\<close>
proof -
  have "DPLL_step (Ms, N) = (Ms', N')" if "DPLL_step (Ms, N) \<noteq> (Ms, N)" \<comment> \<open>W did take a step\<close>
    using step that snd_DPLL_step[of Ms N]
    by (cases \<open>DPLL_step (Ms, N)\<close>) (auto simp: do_dpll\<^sub>\<T>_step_def Let_def split: option.splits)
  moreover have ?thesis if I1: \<open>DPLL_step (Ms, N) = (Ms', N')\<close>
  proof - \<comment> \<open>If a step on W occurred, we know by the abstract calculus that it is also a \<T> step\<close>
    have \<open>dpll\<^sub>W (toS' (Ms, N)) (toS' (Ms', N'))\<close> using DPLL_step_is_a_dpll\<^sub>W_step[OF I1[symmetric] neq] 
      by auto 
    then show ?thesis by (rule dpll\<^sub>W_step)
  qed
  moreover have ?thesis if I2: \<open>DPLL_step (Ms, N) = (Ms, N)\<close> \<comment> \<open>W did not take step\<close>
  proof (cases \<open>\<T>_solver (map lit_of Ms)\<close>)
    case None
    have \<open>do_dpll\<^sub>\<T>_step \<T>_solver (Ms, N) = (Ms, N)\<close>
      unfolding do_dpll\<^sub>\<T>_step_def using I2 using None by auto 
    then show ?thesis using step neq by auto \<comment> \<open>Trail is \<T> consistent, no proper step can occur\<close>
  next
    case (Some \<eta>) \<comment> \<open>Trail is \<T> inconsistent\<close>
    obtain m' m where bt: \<open>backtrack_split Ms = (m', m)\<close>
      using surjective_pairing by blast
    then show ?thesis
    proof (cases \<open>m\<close>) 
      case Nil \<comment> \<open>m can not be empty as we assume to take a proper step\<close>
      then have \<open>do_dpll\<^sub>\<T>_step \<T>_solver (Ms, N) = (Ms, N)\<close> unfolding do_dpll\<^sub>\<T>_step_def
        using bt that by (auto split: option.splits) 
      then show ?thesis using neq step
        by auto 
    next
      case (Cons a list) \<comment> \<open>We can do a \<T> backtrack\<close>
      have \<open>trail (toS' (Ms, N)) = Ms\<close> by auto
      moreover have \<open>backtrack_split Ms = (m', a # list)\<close>
        by (simp add: bt Cons)
      moreover have \<open>do_dpll\<^sub>\<T>_step \<T>_solver (Ms, N) = (Propagated (- (lit_of a)) () # list, N)\<close>
        unfolding do_dpll\<^sub>\<T>_step_def
        using Some calculation(2) that by auto 
      moreover have \<open>is_decided a\<close>
        using bt Cons by (metis backtrack_split_snd_hd_decided list.discI list.sel(1) snd_eqD)
      moreover have \<open>\<not> lits_of_l (trail (toS' (Ms, N))) \<Turnstile>\<^sub>\<T> P\<close> \<comment> \<open>Establish premise of backtracking\<close>
      proof -
        have cons: \<open>consistent_interp (set (map lit_of Ms))\<close>
          using inv by (auto simp: lits_of_def)
        have fin: \<open>finite (set (map lit_of Ms))\<close>
          by auto  
        have atms: \<open>atm_of ` set (map lit_of Ms) \<subseteq> atms_of_mm (clss_of N)\<close>
          using inv
          using atms_of_mm_state\<^sub>\<T>_clauses_equals calculation(1) state\<^sub>\<T>_trail_equals_state
          by (metis case_prod_conv dpll\<^sub>W_all_inv_dest(2) set_lit_of_is_lits_of_l snd_eqD) 
        then show ?thesis
          using Some \<T>_solver_correctD2[OF solver cons] theory_conflict_subset[OF cons fin]
          using calculation(1) by (metis set_lit_of_is_lits_of_l) 
      qed
      ultimately show ?thesis using dpll\<^sub>\<T>.backtrack\<^sub>\<T>
        using step by auto 
    qed
  qed
  ultimately show ?thesis
    by auto
qed 

lemma do_dpll\<^sub>\<T>_step_inv:
  assumes step: \<open>do_dpll\<^sub>\<T>_step \<T>_solver (Ms, N) = (Ms', N')\<close> and 
           inv: \<open>dpll\<^sub>W_all_inv (state\<^sub>\<T> (toS' (Ms, N)))\<close> and 
        solver: \<open>\<T>_solver_correct \<T>_solver N\<close>
  shows \<open>dpll\<^sub>W_all_inv (state\<^sub>\<T> (toS' (Ms', N')))\<close>
proof(cases \<open>(Ms', N') \<noteq> (Ms, N)\<close>)
  case True
  have \<open>dpll\<^sub>\<T> (toS' (Ms, N)) (toS' (Ms', N'))\<close>
    by (rule do_dpll\<^sub>\<T>_step_is_a_dpll\<^sub>\<T>_step[OF inv step True[symmetric] solver])
  then show ?thesis using dpll\<^sub>\<T>_inv[OF _ inv] by auto
next
  case False \<comment> \<open>No step was taken, invariant is preserved trivially\<close>
  then show ?thesis
    using inv by auto 
qed

lemma do_dpll\<^sub>\<T>_step_stuck_no_decision:
  assumes stuck: \<open>do_dpll\<^sub>\<T>_step \<T>_solver (Ms, N) = (Ms, N)\<close> and
          stepW: \<open>DPLL_step (Ms, N) = (Ms, N)\<close> and
          some:  \<open>\<T>_solver (map lit_of Ms) = Some \<eta>\<close>
  shows \<open>\<forall>L \<in> set Ms. \<not> is_decided L\<close>
proof -
  obtain M1 M2 where bt: \<open>backtrack_split Ms = (M1, M2)\<close>
    by (cases \<open>backtrack_split Ms\<close>)
  have \<open>M2 = []\<close>
  proof (rule ccontr)
    assume \<open>M2 \<noteq> []\<close>
    then obtain L M where M2: \<open>M2 = L # M\<close>
      by (cases M2) auto
    have new: \<open>Propagated (- lit_of L) () # M = Ms\<close>
      using stuck stepW some bt M2 by (auto simp: do_dpll\<^sub>\<T>_step_def)
    have split: \<open>Ms = M1 @ L # M\<close>
      using backtrack_split_list_eq[of Ms] bt M2 by auto
    have dec: \<open>is_decided L\<close>
      using backtrack_split_snd_hd_decided[of Ms] bt M2 by auto
    show False
      using new split dec by (cases M1; cases L) auto
  qed
  then show ?thesis
    using backtrack_snd_empty_not_decided bt by auto
qed

lemma DPLL_step_stuck_total:
  assumes stuck: \<open>DPLL_step (Ms, N) = (Ms, N)\<close> and
          cons: \<open>consistent_interp (lits_of_l Ms)\<close> and
          sat: \<open>Ms \<Turnstile>asm clss_of N\<close> and
          atms_sub: \<open>atm_of ` lits_of_l Ms \<subseteq> atms_of_mm (clss_of N)\<close>
  shows \<open>atm_of ` lits_of_l Ms = atms_of_mm (clss_of N)\<close>
proof -
  have no_conf: \<open>\<not> (\<exists>C \<in> set N. \<forall>L \<in> set C. -L \<in> lits_of_l Ms)\<close>
  proof
    assume \<open>\<exists>C \<in> set N. \<forall>L \<in> set C. -L \<in> lits_of_l Ms\<close>
    then obtain C where in_N: \<open>C \<in> set N\<close> and falsified: \<open>\<forall>L \<in> set C. -L \<in> lits_of_l Ms\<close>
      by auto
    have \<open>lits_of_l Ms \<Turnstile> mset C\<close>
      using sat in_N by (auto simp: true_annots_true_cls true_clss_def)
    then obtain L where \<open>L \<in> set C\<close> \<open>L \<in> lits_of_l Ms\<close>
      by (auto simp: true_cls_def)
    then show False
      using falsified cons by (auto simp: consistent_interp_def)
  qed
  have unused: \<open>find_first_unused_var N (lits_of_l Ms) = None\<close>
    using stuck no_conf by (auto simp: DPLL_step_def split: option.splits if_splits)
  have \<open>atms_of_mm (clss_of N) \<subseteq> atm_of ` lits_of_l Ms\<close>
    using unused by (auto simp: atms_of_ms_def atms_of_def)
  then show ?thesis
    using atms_sub by auto
qed

lemma do_dpll\<^sub>\<T>_step_stuck_conclusive:
  assumes stuck: \<open>do_dpll\<^sub>\<T>_step \<T>_solver (Ms, N) = (Ms, N)\<close> and 
            inv: \<open>dpll\<^sub>W_all_inv (state\<^sub>\<T> (toS' (Ms, N)))\<close> and 
         solver: \<open>\<T>_solver_correct \<T>_solver N\<close>
  shows \<open>conclusive_dpll\<^sub>\<T>_state (toS' (Ms, N))\<close>
proof -
  have stepW: \<open>DPLL_step (Ms, N) = (Ms, N)\<close>
    using stuck snd_do_dpll\<^sub>\<T>_step [of \<T>_solver Ms N] snd_DPLL_step[of Ms N]
    by (cases \<open>DPLL_step (Ms, N)\<close>) (auto simp: do_dpll\<^sub>\<T>_step_def split: if_splits)
  have tr: \<open>trail (toS' (Ms, N)) = Ms\<close>
    by auto
  have cons: \<open>consistent_interp (lits_of_l Ms)\<close>
    using inv state\<^sub>\<T>_trail_equals_state by (auto simp: dpll\<^sub>W_all_inv_def)
  have atms_sub: \<open>atm_of ` lits_of_l Ms \<subseteq> atms_of_mm (clss_of N)\<close>
    using inv atms_of_mm_state\<^sub>\<T>_clauses_equals state\<^sub>\<T>_trail_equals_state
    apply (auto simp: dpll\<^sub>W_all_inv_def image_image atms_of_ms_def)
    by (metis (no_types, lifting) ext UN_iff atms_of_ms_def atms_of_ms_mset_unfold image_subset_iff multiset.set_map set_mset_mset) 
  note ms_cons = cons[folded set_lit_of_is_lits_of_l]
  note ms_atms = atms_sub[folded set_lit_of_is_lits_of_l]
  have \<open>conclusive_dpll\<^sub>W_state (toS' (Ms, N))\<close>
    using stepW DPLL_step_stuck_final_state by force
  then show ?thesis
    unfolding conclusive_dpll\<^sub>W_state_def
  proof (elim disjE)
    assume A1: \<open>trail (toS' (Ms, N)) \<Turnstile>asm clauses (toS' (Ms, N))\<close>
    then have total: \<open>atm_of ` lits_of_l Ms = atms_of_mm (clss_of N)\<close>
      using DPLL_step_stuck_total[OF stepW cons] using atms_sub by auto 
    show ?thesis
    proof (cases \<open>\<T>_solver (map lit_of Ms)\<close>)
      case None
      have \<open>lits_of_l Ms \<Turnstile>\<^sub>\<T> P\<close>
        using \<T>_solver_correctD1[OF solver ms_cons total[folded set_lit_of_is_lits_of_l] None]
        by (simp add: lits_of_def) 
      then show ?thesis
        using A1 tr by (auto simp: conclusive_dpll\<^sub>\<T>_state_def)
    next
      case (Some \<eta>)
      have no_dec: \<open>\<forall>L \<in> set Ms. \<not> is_decided L\<close>
        using do_dpll\<^sub>\<T>_step_stuck_no_decision[OF stuck stepW Some] .
      have incons: \<open>\<not> lits_of_l Ms \<Turnstile>\<^sub>\<T> P\<close>
        using \<T>_solver_correctD2[OF solver ms_cons ms_atms Some] theory_conflict_subset cons
        by (auto simp: lits_of_def)
      obtain C where cnot: \<open>Ms \<Turnstile>as CNot C\<close> and
                     valid: \<open>P \<Turnstile>\<^sub>\<T>\<^sub>s {#C#}\<close> and
                     simple: \<open>C \<in> simple_clss (atm_of ` lits_of_l Ms)\<close>
        using theory_conflict_trail[OF cons incons] by auto
      have \<open>C \<in># simple_clss_theory (clss_of N)\<close>
        using valid simple total set_mset_simple_clss_theory by auto
      then show ?thesis
        using cnot no_dec tr by (auto simp: conclusive_dpll\<^sub>\<T>_state_def)
    qed
  next
    assume \<open>(\<forall>L\<in>set (trail (toS' (Ms, N))). \<not> is_decided L) \<and>
            (\<exists>C\<in>#clauses (toS' (Ms, N)). trail (toS' (Ms, N)) \<Turnstile>as CNot C)\<close>
    then show ?thesis
      by (auto simp: conclusive_dpll\<^sub>\<T>_state_def)
  qed
qed

lemma dpll\<^sub>\<T>_is_wf:
  shows \<open>wf {(S', S). (toS' S', toS' S) \<in> {(T', T). dpll\<^sub>W_all_inv (state\<^sub>\<T> T) \<and> dpll\<^sub>\<T> T T'}}\<close>
  using wf_if_measure_f[OF wf_dpll\<^sub>\<T>, of \<open>toS'\<close>] by auto

lemma dpll\<^sub>\<T>_partial_wf_induct:
  assumes stateS: \<open>S = (Ms, N)\<close> and
          stateS': \<open>S'' = (Ms', N')\<close> and
          inv: \<open>dpll\<^sub>W_all_inv (state\<^sub>\<T> (toS' S))\<close> and
          run: \<open>dpll\<^sub>\<T>_partial \<T>_solver S = S''\<close> and
          solver: \<open>\<T>_solver_correct \<T>_solver N\<close>
  shows \<open>do_dpll\<^sub>\<T>_step \<T>_solver S'' = S'' \<and> (dpll\<^sub>\<T>\<^sup>*\<^sup>* (toS' S) (toS' S'')) \<and> N = N' \<and> dpll\<^sub>W_all_inv (state\<^sub>\<T> (toS' S''))\<close>
     using dpll\<^sub>\<T>_is_wf stateS inv run
    proof (induction S arbitrary: Ms rule: wf_induct_rule)
      case (less S)
      then show ?case proof (cases \<open>do_dpll\<^sub>\<T>_step \<T>_solver S = S\<close>)
        case True \<comment> \<open>Base case, all three conjuncts hold trivially\<close>
        then have \<open>dpll\<^sub>\<T>_partial \<T>_solver S = S\<close>
          by (simp add: dpll\<^sub>\<T>_partial.simps)
        then show ?thesis using less True stateS' by auto
      next
        case False \<comment> \<open>Step, the state did change, obtain the new state S'\<close>
        then obtain S' where T_step: \<open>do_dpll\<^sub>\<T>_step \<T>_solver S = S'\<close> and 
                             inv_S': \<open>dpll\<^sub>W_all_inv (state\<^sub>\<T> (toS' S'))\<close> and 
                               step: \<open>dpll\<^sub>\<T> (toS' S) (toS' S')\<close> and 
                              snd_N: \<open>snd S' = N\<close>
          using less.prems(1,2) solver
          by (metis (mono_tags, lifting) prod.exhaust_sel snd_do_dpll\<^sub>\<T>_step do_dpll\<^sub>\<T>_step_inv do_dpll\<^sub>\<T>_step_is_a_dpll\<^sub>\<T>_step)      
        then have wf_step: \<open>(S', S) \<in> {(S', S). (toS' S', toS' S) \<in> {(T', T). dpll\<^sub>W_all_inv (state\<^sub>\<T> T) \<and> dpll\<^sub>\<T> T T'}}\<close>
          using less.prems(2) by auto \<comment> \<open>By previous lemmas we know the new state S' is smaller\<close>
        have H: \<open>dpll\<^sub>\<T>_partial \<T>_solver S' = S''\<close> \<comment> \<open>The new state ends up in the final state\<close>
          using dpll\<^sub>\<T>_partial.simps[of \<T>_solver S] False T_step less.prems(3)
          by (simp add: Let_def) 
        obtain Ms'' where pair: \<open>S' = (Ms'', N)\<close> \<comment> \<open>Needed to apply the IH with arbitrary trail\<close>
      using prod.exhaust_sel snd_N by blast 
    then show ?thesis using less(1)[OF wf_step pair inv_S' H] step by auto
  qed
qed

lemma final_trail:
  assumes solver: \<open>\<T>_solver_correct \<T>_solver N\<close> and 
             run: \<open>dpll\<^sub>\<T>_partial \<T>_solver ([], N) = (M, N')\<close>
  shows \<open>consistent_interp (set (map lit_of M))\<close>
    and \<open>atm_of ` set (map lit_of M) \<subseteq> atms_of_mm (clss_of N)\<close>
    and \<open>N' = N\<close>
  sorry
(*
proof -
  have init: \<open>dpll\<^sub>W_all_inv (dpll_mia.state\<^sub>\<T> II (toS' ([], N)))\<close>
    by (auto simp: dpll\<^sub>W_all_inv_def)
  have solver: \<open>mia.\<T>_solver_correct (int_vars_set II) (mia_\<T>_solver\<^sub>C c II) N\<close>
    unfolding N by (rule mia_solver_correct)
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
*)

theorem dpll\<^sub>\<T>_partial_correct:
  assumes run: \<open>dpll\<^sub>\<T>_partial \<T>_solver ([], N) = (M, N')\<close> and
       solver: \<open>\<T>_solver_correct \<T>_solver N\<close>
  shows \<open>(M \<Turnstile>asm clss_of N \<and> lits_of_l M \<Turnstile>\<^sub>\<T> P) \<longleftrightarrow> satisfiable\<^sub>\<T> (set_mset (clss_of N))\<close>
proof -
  have inv\<^sub>0: \<open>dpll\<^sub>W_all_inv (state\<^sub>\<T> (toS' ([], N)))\<close>
    using rtranclp_dpll\<^sub>W_inv_starting_from_0 by fastforce
  have fixp: \<open>do_dpll\<^sub>\<T>_step \<T>_solver (M, N') = (M, N')\<close> and
       rt: \<open>dpll\<^sub>\<T>\<^sup>*\<^sup>* (toS' ([], N)) (toS' (M, N'))\<close> and
       NN: \<open>N = N'\<close> and
       inv: \<open>dpll\<^sub>W_all_inv (state\<^sub>\<T> (toS' (M, N')))\<close>
    using dpll\<^sub>\<T>_partial_wf_induct[OF _ _ inv\<^sub>0 run solver] by blast+
  then have \<open>conclusive_dpll\<^sub>\<T>_state (toS' (M, N'))\<close>
    using do_dpll\<^sub>\<T>_step_stuck_conclusive solver by auto
  then show ?thesis
    using dpll\<^sub>\<T>_conclusive_state_correct fixp rt NN inv
    by fastforce 
qed

end

(*Code gen test for partial function*)
export_code dpll\<^sub>\<T>_partial in Haskell

end