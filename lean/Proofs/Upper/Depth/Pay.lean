import Proofs.Upper.Depth.Lift

/-! A large starting stock can pay for every step of a short word.
This allows initial truncation separately in each coordinate. -/

namespace VASS.Ordinary.Depth

variable {d A V : ℕ} {G : List (Arc d)} {Q : Finset ℕ} {w : List (Arc d)}
    {x y x' : Config d} {q : ℕ}

theorem credit (h : Run G x w y) (hb : DataBound G Q V) (hp : x'.pc = x.pc)
    (he : ∀ i, x.stock i ≤ x'.stock i ∨ A+V*w.length ≤ x'.stock i) :
    ∃ y', Run G x' w y' ∧ y'.pc = y.pc ∧ ∀ i, y.stock i ≤ y'.stock i ∨ A ≤ y'.stock i := by
  induction h generalizing x' with
  | nil => exact ⟨_,.nil _,hp,by simpa using he⟩
  | @cons x y z a w ha hf _ ih =>
    have h₀ (i) : (y.stock i : ℤ) ≤ x'.stock i + a.change i ∨
        (A : ℤ)+((V*w.length : ℕ) : ℤ) ≤ x'.stock i + a.change i := by
      have hh := hf.2.2 i
      have hv := (hb a ha).2 i
      have e := he i
      rw [List.length_cons,Nat.mul_succ] at e
      omega
    have hn (i) : 0 ≤ (x'.stock i : ℤ) + a.change i := by have := h₀ i;omega
    let y' : Config d := ⟨a.dst,fun i => ((x'.stock i : ℤ)+a.change i).toNat⟩
    have hf' : a.Fires x' y' := ⟨hp.trans hf.1,rfl,fun i => Int.toNat_of_nonneg (hn i)⟩
    have h₁ (i) : y.stock i ≤ y'.stock i ∨ A+V*w.length ≤ y'.stock i := by
      have := h₀ i
      have := hf'.2.2 i
      omega
    obtain ⟨z',hz,hc,he⟩ := ih (hf'.2.1.trans hf.2.1.symm) h₁
    exact ⟨z',.cons ha hf' hz,hc,he⟩

theorem walk_trace {p : ℕ} (h : Walk G p w q) :
    Trace (Step G ∅ 0) (p,fun _ => 0) w (q,fun _ => 0) := by
  induction h with
  | nil => exact .nil _
  | cons ha _ ih =>
    exact .cons ⟨ha,rfl,rfl,fun i => False.elim (Finset.notMem_empty _ i.property),fun i => False.elim (Finset.notMem_empty _ i.property)⟩ ih

theorem pay (h : Walk G x.pc w q) (hb : DataBound G Q V)
    (he : Deep (A+V*w.length) x) :
    ∃ y, Run G x w y ∧ y.pc = q ∧ Deep A y := by
  have hp : view ∅ x = (x.pc,fun _ => 0) :=
    Prod.ext rfl (funext fun i => False.elim (Finset.notMem_empty _ i.property))
  obtain ⟨y,hy,hq,hf⟩ := lift (walk_trace h) hb hp (fun i _ => he i)
  exact ⟨y,hy,congrArg Prod.fst hq,fun i => hf i (by simp)⟩

end VASS.Ordinary.Depth
