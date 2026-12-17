import Proofs.Upper.Graph.Erase
import Proofs.Upper.Graph.Effects
import Statements.Rounding

/-! A fixed potential controls inactive rows. Active rows can instead
supply the maximum possible loss on one word. -/

namespace VASS.Ordinary

variable {d p q V : ℕ} {G w : List (Arc d)} {x y : Config d} {j : Fin d}

theorem Walk.inactive (h : Walk G p w p) (hc : ∀ c, SimpleCycle G c → effect c j = 0) :
    effect w j = 0 := by
  obtain ⟨cs,he,hp⟩ := h.cycles
  rw [effect_perm hp]
  clear hp
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.flatten_cons,effect_append,hc _ (he _ List.mem_cons_self),
      ih (fun a ha => he a (List.mem_cons_of_mem _ ha)),add_zero]

theorem potential_floor : PotentialFloor := by
  intro d G x j hc hp q w h
  obtain ⟨⟨r,hr⟩,u,hu,he⟩ := hp q ⟨w,h⟩
  have h₁ := (h.append hr).inactive hc
  have h₂ := (hu.append hr).inactive hc
  rw [effect_append] at h₁ h₂
  omega

theorem Floor.next (h : Floor G x j) (hr : Run G x w y) : Floor G y j := by
  intro q u hu
  have e := h q _ (hr.walk.append hu)
  rw [effect_append,← add_assoc,← hr.effect_eq] at e
  exact e

/-- The alternative can be chosen separately for every site. -/
theorem Walk.pay_floor (h : Walk G x.pc w q) (hb : ∀ a ∈ G, ∀ j, (a.change j).natAbs ≤ V)
    (he : ∀ j, Floor G x j ∨ w.length * V ≤ x.stock j) :
    ∃ y, Run G x w y ∧ y.pc = q := by
  induction w generalizing x with
  | nil =>
    have hp : x.pc = q := by generalize x.pc = p at h ⊢;cases h;rfl
    exact ⟨x,.nil _,hp⟩
  | cons a w ih =>
    obtain ⟨hp,ha,hw⟩ := Walk.cons_iff.mp h
    have hs : Walk G x.pc [a] a.dst := by rw [hp];exact .single ha
    have hn (j) : 0 ≤ (x.stock j : ℤ) + a.change j := by
      rcases he j with hf | he'
      · simpa using hf _ _ hs
      · rw [List.length_cons,Nat.succ_mul] at he'
        have := hb a ha j
        omega
    let z : Config d := ⟨a.dst,fun i => ((x.stock i : ℤ)+a.change i).toNat⟩
    have hf : a.Fires x z := ⟨hp,rfl,fun j => Int.toNat_of_nonneg (hn j)⟩
    have he' (j) : Floor G z j ∨ w.length * V ≤ z.stock j := by
      rcases he j with hg | hg
      · exact .inl (hg.next (.single ha hf))
      · right
        rw [List.length_cons,Nat.succ_mul] at hg
        have := hb a ha j
        have := hf.2.2 j
        omega
    obtain ⟨y,hy,hq⟩ := ih (x := z) hw he'
    exact ⟨y,.cons ha hf hy,hq⟩

end VASS.Ordinary
