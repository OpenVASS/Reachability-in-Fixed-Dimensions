import Statements.GuardMap
import Proofs.Upper.Graph.Effects

namespace VASS.Ordinary.Raw.GuardMap

variable {d p q r k b L M N B R : ℕ} {G H W w u v : List (Arc d)}
    {x y z X Y Z : Config d} {i j l : Fin d} {a e : Arc d} {s : Stocking d}
    {J K : Journey d} {f : GuardMap d}

theorem Ties.row (h : f.Ties s x X) (i : Fin d) :
    (f.weight i : ℤ) * x.stock i = X.stock (f.index i) + (f.offset x.pc i : ℤ) + s i := by
  exact_mod_cast h.2 i

theorem Ties.unique (h : f.Ties s x X) (h' : f.Ties s y X) (hf : f.Sound G) : x = y := by
  have he := h.1.trans h'.1.symm
  apply Config.eq he
  intro i
  apply Nat.eq_of_mul_eq_mul_left (hf.positive i)
  rw [h.2,h'.2,he]

theorem formula (hf : f.Sound G) (hx : f.Ties s x X)
    (ha : a ∈ G) (hp : x.pc = a.src) (i : Fin d) :
    (f.weight i : ℤ)*(x.stock i + a.change i) =
      X.stock (f.index i) + f.update a (f.index i) + f.offset a.dst i + s i := by
  rw [mul_add,hx.row,hp,add_assoc (X.stock (f.index i) : ℤ) (f.update a (f.index i)),hf.step a ha]
  omega

theorem forward_step (hf : f.Sound G) (hs : f.Tight s) (hx : f.Ties s x X)
    (ha : a ∈ G) (he : a.Fires x y) : ∃ Y, (f.edge a).Fires X Y ∧ f.Ties s y Y := by
  have h (i) := formula hf hx ha he.1 i
  have hp (i) : 0 ≤ (X.stock i : ℤ) + f.update a i := by
    by_cases hi : f.index i = i
    · obtain ⟨j,hj,ht⟩ := hs a.dst i
      have h₁ := h j
      rw [hj,hi,← he.2.2] at h₁
      have h₂ := mul_nonneg (Int.natCast_nonneg (f.weight j)) (Int.natCast_nonneg (y.stock j))
      omega
    rw [hf.unused _ ha i hi,add_zero]
    exact Int.natCast_nonneg _
  let Y : Config d := ⟨a.dst, fun i => ((X.stock i : ℤ) + f.update a i).toNat⟩
  have hY (i) : (Y.stock i : ℤ) = X.stock i + f.update a i := Int.toNat_of_nonneg (hp i)
  refine ⟨Y,⟨hx.1.symm.trans he.1,rfl,hY⟩,he.2.1,fun i => ?_⟩
  apply Int.ofNat_inj.mp
  rw [Int.natCast_mul,Int.natCast_add,Int.natCast_add,hY,he.2.1,he.2.2,h]

theorem backward_step (hf : f.Sound G) (hx : f.Ties s x X)
    (ha : a ∈ G) (he : (f.edge a).Fires X Y) : ∃ y, a.Fires x y ∧ f.Ties s y Y := by
  have hp : x.pc = a.src := hx.1.trans he.1
  have h (i) : (f.weight i : ℤ)*(x.stock i + a.change i) =
      Y.stock (f.index i) + (f.offset a.dst i : ℤ) + s i := by
    rw [formula hf hx ha hp,he.2.2];rfl
  have h₁ (i) : 0 ≤ (x.stock i : ℤ) + a.change i := by
    apply nonneg_of_mul_nonneg_right _ (show (0 : ℤ) < f.weight i by exact_mod_cast hf.positive i)
    rw [h];omega
  let y : Config d := ⟨a.dst,fun i => ((x.stock i : ℤ) + a.change i).toNat⟩
  have hy (i) : (y.stock i : ℤ) = x.stock i + a.change i := Int.toNat_of_nonneg (h₁ i)
  refine ⟨y,⟨hp,rfl,hy⟩,he.2.1.symm,fun i => ?_⟩
  apply Int.ofNat_inj.mp
  rw [Int.natCast_mul,Int.natCast_add,Int.natCast_add,hy,h]

end VASS.Ordinary.Raw.GuardMap
