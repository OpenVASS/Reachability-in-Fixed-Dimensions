import Statements.ResidualAccess
import Proofs.Upper.Depth.Trace
import Proofs.Upper.Graph.Effects
import Mathlib.Data.Fintype.BigOperators

/-! Erase repeated vertices of the control graph lifted by residues,
without claiming that the resulting word was a feasible run. -/

namespace VASS.Ordinary.Access

variable {d D : ℕ} {G : List (Arc d)} {w : List (Arc d)} {p q : ℕ}

def digit (h : 0 < D) (z : ℤ) : Fin D :=
  have hp : (0 : ℤ) < D := by exact_mod_cast h
  ⟨(z%D).toNat,(Int.toNat_lt (Int.emod_nonneg _ hp.ne')).mpr (Int.emod_lt_of_pos _ hp)⟩

theorem digit_eq (h : 0 < D) (z : ℤ) : ((digit h z).val : ℤ) ≡ z [ZMOD (D : ℤ)] := by
  have hp : (0 : ℤ) < D := by exact_mod_cast h
  unfold Int.ModEq digit
  dsimp only
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne'),Int.emod_emod]

abbrev Digits (d D : ℕ) := Fin d → Fin D

def step (G : List (Arc d)) (D : ℕ) (s : ℕ × Digits d D) (a : Arc d)
    (t : ℕ × Digits d D) :=
  a ∈ G ∧ s.1 = a.src ∧ t.1 = a.dst ∧
    ∀ i, ((t.2 i).val : ℤ) ≡ (s.2 i).val + a.change i [ZMOD (D : ℤ)]

theorem lift (h : Walk G p w q) (hd : 0 < D) (x : Digits d D) :
    ∃ y, Trace (step G D) (p,x) w (q,y) := by
  induction h generalizing x with
  | nil => exact ⟨_,.nil _⟩
  | @cons a w q ha _ ih =>
    let z := fun i => digit hd ((x i).val + a.change i)
    obtain ⟨y,hy⟩ := ih z
    exact ⟨y,.cons ⟨ha,rfl,rfl,fun i => digit_eq hd _⟩ hy⟩

theorem project {s t : ℕ × Digits d D} (h : Trace (step G D) s w t) :
    Walk G s.1 w t.1 ∧
      ∀ i, ((t.2 i).val : ℤ) ≡ (s.2 i).val + effect w i [ZMOD (D : ℤ)] := by
  induction h with
  | nil => exact ⟨.nil _,fun _ => by simp⟩
  | @cons s u t a w ha _ ih =>
    refine ⟨Walk.cons_iff.mpr ⟨ha.2.1,ha.1,ha.2.2.1 ▸ ih.1⟩,fun i => ?_⟩
    rw [effect_cons,← add_assoc]
    exact (ih.2 i).trans ((ha.2.2.2 i).add_right _)

theorem shorten : Shorten := by
  intro d G Q D hd hq p q w h
  let x : Digits d D := fun _ => ⟨0,hd⟩
  obtain ⟨y,hy⟩ := lift h hd x
  have hm (s : Trace.Active (step G D)) : s.val.1 ∈ Q := by
    obtain ⟨a,_,ha,he,_⟩ := s.property
    rw [he]
    exact hq _ ha
  let key : Trace.Active (step G D) → Q × Digits d D := fun s => (⟨_,hm s⟩,s.val.2)
  have hi : Function.Injective key := by
    intro a b he
    exact Subtype.ext (Prod.ext (congrArg (fun s => s.1.val) he) (congrArg (fun s : Q × Digits d D => s.2) he))
  obtain ⟨u,hu,hl⟩ := hy.trim key hi
  refine ⟨u,(project hu).1,?_,fun i => ?_⟩
  · simpa only [Digits,Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin]
      using hl
  · exact (Int.ModEq.refl _).add_left_cancel (((project hu).2 i).symm.trans ((project hy).2 i))

end VASS.Ordinary.Access
