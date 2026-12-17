import Proofs.Upper.TileEdits.Split

/-! Replacing a whole marked return leaves the readings at the
entrance to every later mark unchanged on all tested sites. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset
open scoped Classical

variable {d k h t b p q r L M R B H m n : ℕ} {S T : Finset (Fin d)}
    {G u v w y z : List (Arc d)} {a : Arc d} {x x' : Row d} {i : Fin d}
    {s s' s₁ s₂ : Multiset (Pattern d)} {e : Pattern d}
    {A : Action d} {as : List (Action d)}

structure Task (d : ℕ) where
  target : Pattern d
  word : List (Arc d)

def Task.valid (G : List (Arc d)) (S : Finset (Fin d)) (b : Task d) :=
  Return G S S (Raw.Terminal.marking b.target.base) b.target.base.pc b.word

def Task.old (b : Task d) := b.target.letters
def Task.extra (b : Task d) : Multiset (Arc d) := b.word

theorem marked_stock (hl : Legal S x w) (p : ℕ) (i : Fin d) (hi : i ∈ S) :
    Raw.Terminal.marking (project S p x) i = x i := by
  simp [Raw.Terminal.marking,project,hi,Int.toNat_of_nonneg (hl.start i hi)]

theorem place_one {b : Task d} (h : Return G S S x p w)
    (he : b.target = ⟨project S p x,w⟩) (hb : b.valid G S) :
    Walk G p b.word p ∧ Legal S x b.word ∧ ∀ i ∈ S, effect b.word i = effect w i := by
  unfold Task.valid at hb
  rw [he] at hb
  refine ⟨hb.trace,hb.legal.increase ?_,fun i hi => (hb.zero i hi).trans (h.zero i hi).symm⟩
  exact fun i hi => (marked_stock h.legal p i hi).le

theorem append_legal (hu : Legal S x u) (hv : Legal S (x + effect y) v)
    (he : ∀ i ∈ S, effect u i = effect y i) : Legal S x (u ++ v) :=
  hu.append (hv.increase fun i hi => by simp only [Pi.add_apply,he i hi,le_refl])

theorem Packed.perform (hp : Packed G S p x w q s) (tasks : Multiset (Task d))
    (hm : tasks.map Task.target ≤ s) (ht : ∀ t ∈ tasks, t.valid G S) :
    ∃ y, Walk G p y q ∧ Legal S x y ∧ (∀ i ∈ S, effect y i = effect w i) ∧
      (y : Multiset (Arc d)) + tasks.bind Task.old =
        (w : Multiset (Arc d)) + tasks.bind Task.extra := by
  induction hp generalizing tasks with
  | skip hw hl =>
    have h₀ := Multiset.map_eq_zero.mp (Multiset.le_zero.mp hm)
    subst tasks
    exact ⟨_,hw,hl,fun _ _ => rfl,by simp⟩
  | @keep p x w hr _ =>
    rcases Multiset.le_singleton.mp hm with he|he
    · have h₀ := Multiset.map_eq_zero.mp he
      subst tasks
      exact ⟨_,hr.trace,hr.legal,fun _ _ => rfl,by simp⟩
    obtain ⟨b,rfl,hb⟩ := Multiset.map_eq_singleton.mp he
    obtain ⟨hw,hl,hz⟩ := place_one hr hb (ht b (by simp))
    exact ⟨_,hw,hl,hz,by simp [Task.old,Task.extra,hb,add_comm]⟩
  | @join p x u q v r s₁ s₂ hl hr ih₁ ih₂ =>
    obtain ⟨l,r,rfl,h₁,h₂⟩ := distribute hm
    obtain ⟨y,hy,hy',he,hu⟩ := ih₁ l h₁ (fun t ht' => ht t (Multiset.mem_add.mpr (.inl ht')))
    obtain ⟨z,hz,hz',hf,hv⟩ := ih₂ r h₂ (fun t ht' => ht t (Multiset.mem_add.mpr (.inr ht')))
    refine ⟨y ++ z,hy.append hz,append_legal hy' hz' he,?_,?_⟩
    · intro i hi
      rw [effect_append,effect_append,he i hi,hf i hi]
    simp only [← Multiset.coe_add,Multiset.add_bind]
    rw [add_add_add_comm,hu,hv,add_add_add_comm]

end VASS.Ordinary.Travel.Pricing.Tiles
