import Proofs.Relations

namespace VASS

variable {X Y ι κ : Type} {V : (X → ℕ) → Prop} {W : (Y → ℕ) → Prop}

/-- Pull a family of arithmetic terms back along an allowed substitution. -/
theorem Arithmetic.subst {f : X → ℕ} (a : Arithmetic V f) {u : Y → X}
    (h : ∀ g, V g → Arithmetic W (g ∘ u)) : Arithmetic W (f ∘ u) := by
  induction a with
  | var hv => exact h _ hv
  | const n => exact .const n
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | sub _ _ h₁ h₂ => exact h₁.sub h₂
  | mul _ _ h₁ h₂ => exact h₁.mul h₂
  | pow _ _ h₁ h₂ => exact h₁.pow h₂

theorem Arithmetic.fst {f : X → ℕ} (a : Arithmetic V f) :
    Arithmetic (withIndex V) (f ∘ Prod.fst) :=
  a.subst fun g hg => .var (.inr ⟨g,hg,rfl⟩)

theorem Arithmetic.index : Arithmetic (withIndex V) Prod.snd := .var (.inl rfl)

theorem Printable.subst {p : X → Program ι} (a : Printable V p) {u : Y → X}
    (h : ∀ g, V g → Arithmetic W (g ∘ u)) : Printable W (p ∘ u) := by
  induction a generalizing Y with
  | const p => exact .const p
  | seq _ _ h₁ h₂ => exact (h₁ h).seq (h₂ h)
  | alt _ _ h₁ h₂ => exact (h₁ h).alt (h₂ h)
  | star _ h₁ => exact (h₁ h).star
  | copies _ b h₁ => exact (h₁ h).copies (b.subst h)
  | @down Z U _ _ _ b h₁ =>
    have lift : ∀ g, withIndex U g →
        Arithmetic (withIndex W) (g ∘ (fun y : Y × ℕ => (u y.1, y.2))) := by
      rintro g (rfl | ⟨f,hf,rfl⟩)
      · exact .index
      · exact (h f hf).fst
    exact (h₁ lift).down (b.subst h)

def UnitOp.map (f : ι → κ) : UnitOp ι → UnitOp κ
  | .inc i => .inc (f i)
  | .dec i => .dec (f i)

def Program.map (f : ι → κ) : Program ι → Program κ
  | .empty => .empty
  | .skip => .skip
  | .act a => .act (a.map f)
  | .seq p q => .seq (p.map f) (q.map f)
  | .alt p q => .alt (p.map f) (q.map f)
  | .star p => .star (p.map f)

theorem Program.map_copies (f : ι → κ) (p : Program ι) (n : ℕ) :
    (p.copies n).map f = (p.map f).copies n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,map,ih,copies]

theorem Program.map_down (f : ι → κ) (p : ℕ → Program ι) (n : ℕ) :
    (Program.down p n).map f = Program.down (fun j => (p j).map f) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [down,map,ih,down]

theorem Printable.map {p : X → Program ι} (h : Printable V p) (f : ι → κ) :
    Printable V (fun x => (p x).map f) := by
  induction h with
  | const p => exact .const (p.map f)
  | seq _ _ h₁ h₂ => exact h₁.seq h₂
  | alt _ _ h₁ h₂ => exact h₁.alt h₂
  | star _ h₁ => exact h₁.star
  | copies _ b h₁ => simp only [Program.map_copies]; exact h₁.copies b
  | down _ b h₁ => simp only [Program.map_down]; exact h₁.down b

end VASS
