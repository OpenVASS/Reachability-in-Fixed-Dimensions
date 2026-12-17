import Proofs.Upper.BoostPorts.Local
import Proofs.Upper.Comparison.Price
import Proofs.Upper.Comparison.Restore

/-! Transfer a local system through a boost. Expose two new ports,
tie them using one shared slack and impose one inequality. -/

namespace VASS.Ordinary.Raw

open Chain Linear Boost

theorem boost_ports : BoostPorts := by
  rintro d J i n D M f g b hf hg hb he hr ⟨s,hs,hs'⟩
  refine ⟨s,by omega,?_⟩
  intro B R hB hd hR ha
  have hp : B^D + (d+1+(M+1)) ≤ B^(D+M+d+4) := Gap.add_power hB (by omega) (by omega)
  obtain ⟨A,hA⟩ := hs' B R hB (by omega) (by omega) ha
  have h₀ := Boost.old A i n he
  have h₁ := local_wrap (J := J) (i := i) (n := n) hA.1
  have h₂ := h₁.impose (Q := M+1) (U := test A f g) (b := fun _ => b) h₀
    (by rw [Fintype.card_unit];omega) (test_fits hf hg)
    (fun _ => hb.trans (le_trans (by omega) (Gap.exp _)))
  refine ⟨_,h₂.enlarge (by omega),?_⟩
  intro v hv hv'
  obtain ⟨ht,hf'⟩ := Model.impose_sound (A := wrap A J i n) (U := test A f g)
    (b := fun _ => b) h₀ hv
  have hu := hf' ()
  rw [read_test] at hu
  obtain ⟨w,hw⟩ := Boost.restore hA ht (fun k => hv' (.inl k))
  exact ⟨w,hr _ _ _ _ hu hw⟩

theorem comparison_ports : ComparisonPorts := by
  intro d J i j π M D n hij h
  have h₀ : ∀ i : Fin d, ((0 : Row d) i).natAbs ≤ M := fun _ => Nat.zero_le _
  constructor
  · intro hL hA
    have := h.small.2 J.start.pc
    have := h.sign J.start.pc
    refine boost_ports J i n D M π.row 0 ((M : ℤ)+π.potential J.start.pc) h.small.1 h₀
      (by omega) ?_ ?_ hA
    · rw [read_nil]
      unfold Price.level at hL
      omega
    · intro x y m w hx hw
      rw [read_nil] at hx
      refine h.high hij ?_ hw
      change (M : ℤ) ≤ Linear.read π.row x - π.potential J.start.pc
      omega
  · intro hL hA
    have h₁ : ∀ i, ((-π.row) i).natAbs ≤ M := by
      intro i
      rw [Pi.neg_apply,Int.natAbs_neg]
      exact h.small.1 i
    refine boost_ports J j n D M 0 (-π.row) (-π.potential J.finish.pc) h₀ h₁
      (by rw [Int.natAbs_neg];exact h.small.2 _) ?_ ?_ hA
    · rw [read_nil,read_neg]
      unfold Price.level at hL
      omega
    · intro x y m w hy hw
      rw [read_nil,read_neg] at hy
      refine h.low hij ?_ hw
      change Linear.read π.row y - π.potential J.finish.pc ≤ 0
      omega

end VASS.Ordinary.Raw
