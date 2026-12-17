import Proofs.Upper.Farkas.Inventory
import Proofs.Upper.Eliminate.Uniform

/-! The elementary bound is independent of the dimension. Only
the numerical magnitude of the requested direction is added. -/

namespace VASS.Ordinary

open Bounds

variable {d : ℕ} {G : List (Arc d)}

namespace Correction

theorem envelope :
    Within Price.family (fun s => length s + coeff s + price s) := by
  have hs := Price.basic
  have hn : Within Price.family Price.count := (hs.add (.const 1)).pow hs
  have hm : Within Price.family magnitude :=
    ((hs.mul ((Within.const 2).pow hs)).add hs).add (.const 1)
  have hc : Within Price.family coeff :=
    (((Within.const 2).mul (((hn.add (.const 1)).add (.const 1)).mul hm)).add
      (.const 1)).pow hs
  have hl : Within Price.family length := (hn.mul hc).mul hs
  have hp : Within Price.family price :=
    (((Within.const 2).mul (((((Within.const 2).mul hs).add
      (hn.add (.const 1))).add (.const 1)).mul hm)).add (.const 1)).pow (hn.add (.const 1))
  exact (hl.add hc).add hp

end Correction

theorem correction_bound : CorrectionBound := by
  obtain ⟨c,hc⟩ := Correction.envelope
  refine ⟨c,?_⟩
  intro d A B b hb N
  have he := hc (A.size+B)
  rcases Correction.quantitative A B b hb with ⟨cs,t,hr,hl,ht⟩|⟨f,hf,hp⟩
  · exact Or.inl ⟨cs,t,hr,hl.trans ((Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans he)),ht.trans ((Nat.le_add_left _ _).trans
        ((Nat.le_add_right _ _).trans he))⟩
  · exact Or.inr ⟨f,hf,fun i => (hp i).trans ((Nat.le_add_left _ _).trans he)⟩

theorem correction_alternative : CorrectionAlternative := by
  intro d G b
  constructor
  · rintro ⟨cs,t,h⟩
    exact h.excludes
  · intro hn
    let x : Config d := ⟨0,fun _ => 0⟩
    let B := Finset.univ.sup (fun i => (b i).natAbs)
    have hb (i) : (b i).natAbs ≤ B := Finset.le_sup
      (f := fun i => (b i).natAbs) (Finset.mem_univ _)
    rcases Correction.quantitative ⟨x,x,G⟩ B b hb with ⟨cs,t,hcs,_⟩|⟨f,hf,_⟩
    · exact ⟨cs,t,hcs⟩
    · exact (hn ⟨f,hf⟩).elim

theorem Priced.separates (h : Priced G) :
    ∃ b f : Row d, (∀ i, (b i).natAbs ≤ 1) ∧ Separating G b f := by
  obtain ⟨f,⟨i,hi⟩,hn⟩ := h
  let c : ℤ := if f i < 0 then 1 else -1
  let b := fun j => if i = j then c else 0
  have he : pairing f b = f i*c := by simp [pairing,b,mul_ite]
  refine ⟨b,f,fun j => ?_,?_,hn⟩
  · unfold b
    split
    · unfold c
      split <;> decide
    · decide
  · rw [he]
    unfold c
    split <;> simp <;> omega

theorem Priced.small :
    ∃ c, ∀ {d : ℕ} (A : Instance d), Priced A.graph →
      ∃ f : Row d, (∃ i, f i ≠ 0) ∧ CycleNonnegative A.graph f ∧
        ∀ i, (f i).natAbs ≤ elementary c A.size := by
  obtain ⟨c,hc⟩ := correction_bound
  obtain ⟨a,ha⟩ := (Price.basic.add (.const 1)).elementary c
  refine ⟨a,?_⟩
  intro d A h
  obtain ⟨b,f,hb,hf⟩ := h.separates
  rcases hc A 1 b hb with ⟨cs,t,hr,_⟩|⟨g,hg,he⟩
  · exact (hr.excludes ⟨f,hf⟩).elim
  exact ⟨g,hg.nonzero,hg.2,fun i => (he i).trans (ha _)⟩

end VASS.Ordinary
