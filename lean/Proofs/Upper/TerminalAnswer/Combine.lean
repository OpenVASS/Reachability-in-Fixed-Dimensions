import Proofs.Upper.TerminalAnswer.Size
import Proofs.Upper.TerminalAnswer.Inner

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Finset

variable {I J H X Y : Type} {U : I → Type} {d N P R W S Q T M B A l r : ℕ}
    {s c : I → ℕ} {F : Family I X J H U d s c} {x u h v : X → ℕ}
    [Fintype X]

variable [Fintype I] [Fintype J] [Fintype H] [∀ i, Fintype (U i)]

theorem private_card (F : Family I X J H U d s c) (i : I) :
    Fintype.card (Family.Private d (s i) (c i)) ≤ F.extent := by
  have h₁ : Fintype.card (Family.Private d (s i) (c i)) ≤ F.volume i := by
    unfold Family.volume Family.Bodies
    omega
  exact h₁.trans ((F.volume_le i).trans (Nat.le_add_left ..))

omit [Fintype X] in
theorem sum_bound {Y : Type} [Fintype Y] {a : Y → ℕ} (ha : Bounded B a)
    (hn : Fintype.card Y ≤ N) (hs : N*B ≤ S) : ∑ i, a i ≤ S := by
  have h := sum_le_sum (s := univ) fun i _ => ha i
  simp only [sum_const,card_univ,smul_eq_mul] at h
  exact h.trans ((Nat.mul_le_mul_right _ hn).trans hs)

theorem answer (hn : 0 < N) (hf : F.extent ≤ N) (hm : M ≤ 2^N)
    (hp : 256*N*N ≤ P) (hs : Scale P R W S Q T) (hx : SmallReadings (2^(R+N)) F.L x)
    (hv : F.Valid M) (ha : F.Solves univ (Family.solutionBound (2*F.extent) M)) :
    ∃ u h, Answer F x u h N R S T Q := by
  have h₀ := F.exterior_size.trans hf
  have hX : Fintype.card X ≤ N := by omega
  have hJ : Fintype.card J ≤ N := by omega
  have hL : Fits (2^N) F.L := fun j i => (hv.equations j i).trans hm
  obtain ⟨u,_,he,hu⟩ := linear_rhs hL (Nat.pow_pos (by decide)) hx
  have hu' := hu.mono (base_cost hs hn hp hX hJ)
  have hb := hs.errors hn hp hX hu'
  obtain ⟨h,hh,hb',hi⟩ := ha
  have hd := direction_cost hs hn hp hf hm
  have hz := sum_bound hb' hX hd
  refine ⟨u,h,hz,hh,hu'.mono hs.reserve,hb,?_,?_,?_,?_⟩
  · intro j
    unfold combine
    rw [read_add,read_smul,hh.1 j,mul_zero,add_zero,he]
  · intro i
    have hx' : h i ≤ S := (single_le_sum (f := h) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hz
    have ht := Nat.mul_le_mul_left T hx'
    have hl := (hu' i).trans hs.reserve
    have := hs.ports
    unfold combine
    omega
  · exact fun j => planned (hh.2 j) (hb _ (fun i => (hv.marks j i).trans hm))
  · intro i
    obtain ⟨b,hb'',hc⟩ := hi i (mem_univ _)
    exact ⟨_,_,inner hc (sum_bound hb'' ((private_card F i).trans hf) hd)
      fun j => hb _ (fun k => ((hv.parts i).outputs j k).trans hm)⟩

end VASS.Ordinary.Raw.Terminal
