import Proofs.Upper.TreeSparsity.Join

namespace VASS.Linear.Tree

open Finset

variable {p h n : ℕ} {K O : Type} {c : K → Finset O} {P R : Finset O}
  {s t : Finset K} {label : K → ℕ} {L : Finset ℕ}
  {v : K → O → ℝ} {w x y : K → ℝ} {r : ℝ} {i : O}

theorem tree_sparsity : TreeSparsity := by
  classical
  intro K O inst dO p h c P s v w r x shape
  induction shape with
  | @leaf h P s hp hc =>
    intro hv hx
    obtain ⟨t,y,ht,hn,hy,hi,he⟩ := keep s P v w hx
    refine ⟨t,y,ht,hn.trans ((Nat.add_le_add_right hp _).trans
      (Nat.le_self_pow (Nat.succ_ne_zero _) _)),hy,hi,?_⟩
    rw [inside_score (fun a ha => hc a (ht ha)) (fun a ha => hv a (ht ha)),
      inside_score hc hv,he]
  | @node h P R s label hp hr hsep hch ih =>
    intro hv hx
    let A := s.image label
    let V (j) := balance v (part s label j) x
    let W (j) := score v w r R (part s label j) x
    obtain ⟨L,b,hl,hn,hb,hbal,hbill⟩ := keep A R V W (x:=fun _=>1) (by simp)
    have cover (a) (ha : a ∈ s) : label a ∈ A := mem_image_of_mem _ ha
    have ih' (j) (hj : j ∈ L) := ih j (hl hj) (fun a ha => hv a ((part_sub ..) ha))
      (fun a ha => hx a ((part_sub ..) ha))
    choose! q u hq hs hu hi hw using ih'
    obtain ⟨t,y,ht,hc,hy,he,hg⟩ := join hsep hv w r hq hs hb hu
    have exactR (i) (hi' : i ∈ R) : balance v t y i = balance v s x i := calc
      _ = balance V L b i := (he i).trans (sum_congr rfl fun j hj =>
        congrArg (b j * ·) (hi j hj i hi'))
      _ = balance V A (fun _ => 1) i := hbal i hi'
      _ = _ := by
        simp only [balance,one_mul,V]
        exact sum_balances cover v x i
    have exactS : score v w r R t y = score v w r R s x := calc
      _ = ∑ j ∈ L, b j * W j := hg.trans (sum_congr rfl fun j hj =>
        congrArg (b j * ·) (hw j hj))
      _ = ∑ j ∈ A, 1 * W j := hbill
      _ = _ := by
        simp only [one_mul,W]
        exact hsep.split cover hv w x r
    refine ⟨t,y,ht,?_,hy,fun i hi' => exactR i (hp hi'),?_⟩
    · rw [pow_succ']
      exact hc.trans (Nat.mul_le_mul_right _ (hn.trans (Nat.add_le_add_right hr _)))
    · rw [score_restrict hp,score_restrict hp v w x,exactS]
      congr 2
      exact sum_congr rfl fun i hi' => congrArg abs (exactR i (mem_sdiff.mp hi').1)

end VASS.Linear.Tree
