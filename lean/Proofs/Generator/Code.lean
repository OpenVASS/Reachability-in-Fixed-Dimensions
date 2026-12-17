import Proofs.Generator.Storage

/-! Composition rules for payments. Only the displayed occurrences of a
bounded read have access to the count of an argument or digit. -/

namespace VASS.Gen

open Action

abbrev Pay := Digits → Action Bank
abbrev Round := ℕ → Digits → Action Bank

def BCode (R : Pay) : Prop :=
  ∀ ⦃X : Type⦄ ⦃V : (X → ℕ) → Prop⦄ ⦃top : X → ℕ⦄, Arithmetic V top → ∀ n : ℕ,
    Multiples (fun D => Writes V (load n D)
      (fun i => fibre (fun l => R (l ++ [top i]))))

abbrev Stage := ℕ × Mem

def stageRead (n D : ℕ) := pairRead pooled (load n D)

def SCode (R : Round) : Prop :=
  ∀ ⦃X : Type⦄ ⦃V : (X → ℕ) → Prop⦄ ⦃top : X → ℕ⦄, Arithmetic V top → ∀ n : ℕ,
    Multiples (fun D => Writes V (stageRead n D)
      (fun i => fibre (fun x => fibre (fun l => R x (l ++ [top i])))))

namespace BCode

variable {R S : Pay}

theorem flow (u : Bank) : BCode (fun _ => Gen.flow u) :=
  fun {_ _ _} _ n => (write_flow _).mono fun _ _ h => store_all h n

theorem tree (f : Tariff) (b : ℕ) : BCode (fun l => Gen.tree f l b) :=
  fun {_ _ _} ht n => tree_code _ n _ ht

theorem suffix (f : Tariff) (b : ℕ) : BCode (fun l => Gen.tree f l.tail b) := by
  intro X V top ht n
  cases n with
  | zero =>
    cases b with
    | zero =>
      apply (write_flow (V := V) (f.eff 1 1)).mono
      exact fun _ _ h => store_zero h fun _ => rfl
    | succ b =>
      apply (write_flow (V := V) (f.eff 0 1)).mono
      exact fun _ _ h => store_zero h fun _ => rfl
  | succ n =>
    apply (tree_code f n b ht).mono
    intro D _ h
    exact store_succ (p := fun i _ l => Gen.tree f (l ++ [top i]) b) (h.right _) fun _ _ _ => rfl

theorem seq (h : BCode R) (g : BCode S) : BCode (fun l => (R l).seq (S l)) := by
  intro X V top ht n
  exact ((h ht n).and (g ht n)).mono fun _ _ ⟨a,b⟩ =>
    (a.seq b).congr fun _ _ _ => by rw [fibre.seq]

theorem star (h : BCode R) : BCode (fun l => (R l).star) := by
  intro X V top ht n
  exact (h ht n).mono fun _ _ a =>
    a.star.congr fun _ _ _ => by rw [fibre.star]

theorem rep (h : BCode R) (j : ℕ) : BCode (fun l => (R l).rep j) := by
  intro X V top ht n
  exact (h ht n).mono fun _ _ a =>
    (a.copies (.const j)).congr fun _ _ _ => by rw [fibre.rep]

theorem stage (h : BCode R) : SCode (fun _ l => R l) :=
  fun {_ _ _} ht n => (h ht n).mono fun _ _ a => a.right pooled

theorem read (h : BCode R) : SCode (fun x l => (R l).bounded x) :=
  fun {_ _ _} ht n => (h ht n).mono fun _ _ a => read_head a

end BCode

namespace SCode

variable {R S : Round}

theorem seq (h : SCode R) (g : SCode S) : SCode (fun x l => (R x l).seq (S x l)) := by
  intro X V top ht n
  exact ((h ht n).and (g ht n)).mono fun _ _ ⟨a,b⟩ =>
    (a.seq b).congr fun _ _ _ => by simp only [fibre.seq]

theorem star (h : SCode R) : SCode (fun x l => (R x l).star) := by
  intro X V top ht n
  exact (h ht n).mono fun _ _ a =>
    a.star.congr fun _ _ _ => by simp only [fibre.star]

theorem alt (h : SCode R) (g : SCode S) : SCode (fun x l => (R x l).alt (S x l)) := by
  intro X V top ht n
  exact ((h ht n).and (g ht n)).mono fun _ _ ⟨a,b⟩ =>
    (a.alt b).congr fun _ _ _ => by simp only [fibre.alt]

/-- Temporarily remove one token. The code only needs the option to
remove it from the readable pair, since full gathering is available. -/
theorem borrow (h : SCode R) :
    SCode (fun x l a b => ∃ j, x = j+1 ∧ R j l a b) := by
  intro X V top ht n
  apply (h ht n).mono
  intro D _ hw
  apply ((pooled_take.left (load n D)).seq (hw.seq (pooled_put.left (load n D)))).congr
  rintro i ⟨x,l,a⟩ ⟨y,s,b⟩
  simp only [fibre,Action.left,tensor,Action.seq,take,put]
  constructor
  · rintro ⟨⟨j,t,c⟩,⟨he,h₁⟩,⟨k,u,d⟩,⟨hj,h₃,h⟩,hy,h₄⟩
    dsimp only at *
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h₁
    obtain ⟨h₄,h₅⟩ := Prod.mk.inj h₄
    subst_vars
    exact ⟨rfl,rfl,_,rfl,h⟩
  · rintro ⟨rfl,rfl,j,rfl,h⟩
    exact ⟨(j,l,a),⟨rfl,rfl⟩,(j,l,b),⟨rfl,rfl,h⟩,rfl,rfl⟩

end SCode
end VASS.Gen
