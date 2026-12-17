import Proofs.Upper.StockService.Prefix

/-! A nonzero coefficient uses one private site at its original cut. A zero
coefficient incurs no access cost and does not impose a new stock test. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d L M N h F P B U k a b c i j p q : ℕ} {J T D W : Finset (Fin d)} {H : Space d}
  {G : List (Arc d)} {C : Chunk d} {u v m : List (Stock d)} {x y : Stock d}

open Classical in
noncomputable def charges {n : ℕ} (f : Fin n → ℝ) := ∑ i, if f i = 0 then 0 else (1 : ℕ)

theorem charges_bound {n : ℕ} {f : Fin n → ℝ} (hf : Times N f) : charges f ≤ N := by
  classical
  obtain ⟨S,hn,hs⟩ := hf
  have h := Finset.sum_le_sum (s := Finset.univ) (f := fun i => if f i = 0 then 0 else (1 : ℕ))
    (g := fun i => if i ∈ S then 1 else 0) (by
      intro i _
      by_cases e : i ∈ S
      · by_cases hi : f i = 0 <;> simp [e,hi]
      simp [e,hs i e])
  exact h.trans (by
    simpa only [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,Nat.cast_id]
      using hn)

open Classical in
theorem scaled_one (hl : G.length ≤ L) (hv : BoundUpdates G L) (hi : a ≤ b)
    {z : Stock d} (ho : OfferedAt G C b z) {w : ℝ} (hw : 0 ≤ w)
    (hp : Ledger.Paid T x [w • z]) :
    Service G C T x a b L h (if w = 0 then 0 else 1) [w • z] := by
  by_cases he : w = 0
  · refine ⟨[],.nil hi,Nat.zero_le _,⟨?_,?_⟩,?_⟩
    · simp [he]
    · simp only [List.map_nil,Ledger.expense_nil]
      exact Ledger.expense_nonneg _
    intro u hu i hi
    obtain rfl := List.eq_nil_of_prefix_nil hu
    simpa using hp.start hi
  obtain ⟨y,hy,hz⟩ := ho
  let Y : Site d := ⟨G,C.waiting,y.pc,marking y,w • z,C.waiting⟩
  have hY : Permitted G C L h b Y := by
    refine ⟨⟨hl,hv,fun _ _ => Int.natCast_nonneg _,.inl ⟨rfl,hz.scale hw⟩⟩,
      List.Subset.refl _,rfl,⟨y,hy,rfl,rfl⟩,?_⟩
    intro i hii
    simp [Y] at hii
  exact ⟨[Y],.cons hi le_rfl hY (.nil le_rfl),by simp [he],Ledger.Preserves.refl _,hp⟩

end VASS.Ordinary.Raw.Terminal.Outer
