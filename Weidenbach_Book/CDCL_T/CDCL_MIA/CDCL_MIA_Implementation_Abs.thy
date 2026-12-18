theory CDCL_MIA_Implementation_Abs
  imports CDCL_MIA_Abstraction CDCL_T.CDCL_T_Implementation
begin

definition cdcl_mia_abs :: \<open>'c :: lira_solver_config \<Rightarrow> var list \<Rightarrow> var mia_formula \<Rightarrow> ((nat \<Rightarrow> rat) \<times> (nat \<Rightarrow> bool)) option\<close> where
  \<open>cdcl_mia_abs c Is F = (let II = int_vars_of_list Is;
                          I = int_vars_set II;
                          (N, atms) = abstract (preprocess_formula I F) in
                          (let (M, _, _, E) = (run_cdcl\<^sub>\<T>_partial (mia_\<T>_solver_abs\<^sub>C c II (nth atms)) N);
                          Ms = map lit_of M
                            in (case E of 
                                  None \<Rightarrow> mia_\<T>_solver_abs c II (nth atms) Ms | 
                                  Some _ \<Rightarrow> None)))\<close>

subsection \<open>Code gen test\<close>
derive (eq) ceq literal
derive (no) ccompare literal
derive (dlist) set_impl literal

derive (eq) ceq annotated_lit
derive (no) ccompare annotated_lit
derive (dlist) set_impl annotated_lit

(*Code gen test*)
definition cdcl_mia_export :: \<open>eq_preprocess \<Rightarrow> nat list \<Rightarrow> nat mia_formula \<Rightarrow> ((nat \<Rightarrow> rat) \<times> (nat \<Rightarrow> bool)) option\<close> where
  \<open>cdcl_mia_export = cdcl_mia_abs\<close>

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

value [code] \<open>map_option (\<lambda>(v, \<beta>). (v 0, [\<beta> 1, \<beta> 2])) (cdcl_mia_abs Preprocess_Eqs [0] F)\<close>


end