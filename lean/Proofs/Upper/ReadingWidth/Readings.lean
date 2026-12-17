import Statements.ReadingWidth
import Proofs.Upper.StoredChunk.Theorem

/-! The residues of the stored readings are a local name for each
lifted control. Only controls in the same component need different
names. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Chunk d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {β : Stock d}
variable {b a g z M T N : ℕ}

variable {I D : Finset (Fin d)} {f : ℕ → ℕ}
variable {i : Fin d} {ξ η : Stocking d} {u v : List (Arc d)} {a' : Arc d}

namespace Seen

def label (B : ℕ) (ξ : Stocking d) : Fin d → Fin (B+1) :=
  fun i => ⟨ξ i % (B+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem eq_of_label (hc : CancelsAt A p) (hn : ¬WidePair A B)
    (hx : Seen A.word A p ξ) (hy : Seen A.word A p η)
    (he : label B ξ = label B η) : ∀ i ∈ A.after, ξ i = η i := by
  intro i hi
  have h₁ : η i ≤ ξ i + B := le_of_not_gt fun h => hn ⟨p,hc,i,hi,ξ,η,hx,hy,h⟩
  have h₂ : ξ i ≤ η i + B := le_of_not_gt fun h => hn ⟨p,hc,i,hi,η,ξ,hy,hx,h⟩
  have h : Nat.ModEq (B+1) (ξ i) (η i) := congrArg Fin.val (congrFun he i)
  exact h.eq_of_abs_lt (by rw [abs_lt]; omega)

theorem relate (hx : Seen K C p ξ) (hy : Seen K C q η) :
    (∃ u, Run K ⟨p,ξ⟩ u ⟨q,η⟩) ∨ (∃ u, Run K ⟨q,η⟩ u ⟨p,ξ⟩) := by
  obtain ⟨u,v,he,hu⟩ := hx
  obtain ⟨w,t,he',hw⟩ := hy
  have h₁ : u <+: C.word := ⟨v,he.symm⟩
  have h₂ : w <+: C.word := ⟨t,he'.symm⟩
  rcases List.prefix_or_prefix_of_prefix h₁ h₂ with ⟨a,rfl⟩ | ⟨a,rfl⟩
  · exact .inl ⟨a,hw.cut_unique hu⟩
  exact .inr ⟨a,hu.cut_unique hw⟩

theorem rigid (hx : Seen K C p ξ) (hy : Seen K C q η)
    (hs : RigidStore K f D) (hf : f p = f q) (he : ∀ i ∈ D, ξ i = η i) : p = q := by
  rcases hx.relate hy with ⟨u,hu⟩|⟨u,hu⟩
  · apply hs p q u hu.walk hf
    intro i hi
    have hr := hu.effect_eq i
    change (η i : ℤ) = ξ i + effect u i at hr
    rw [he i hi] at hr
    omega
  symm
  apply hs q p u hu.walk hf.symm
  intro i hi
  have hr := hu.effect_eq i
  change (ξ i : ℤ) = η i + effect u i at hr
  rw [he i hi] at hr
  omega

theorem image (hx : Seen K C p ξ) (hs : StoredChunk G K f D A C) :
    Seen A.word A (f p) ξ := by
  obtain ⟨u,v,he,hu⟩ := hx
  rw [← hs.forget]
  refine ⟨u.map (Travel.relabel f),v.map (Travel.relabel f),?_,?_⟩
  · change C.word.map _ = _
    rw [he,List.map_append]
  have ht := Placement.projectRun hu hs.edge
  apply ht.restrict
  change _ ⊆ C.word.map _
  rw [he,List.map_append]
  exact fun _ h => List.mem_append_left _ h

theorem endpoints (hc : Run K C.start C.word C.finish) (he : a' ∈ C.word) :
    (∃ ξ, Seen K C a'.src ξ) ∧ (∃ η, Seen K C a'.dst η) := by
  obtain ⟨u,v,h⟩ := List.append_of_mem he
  rw [h] at hc
  obtain ⟨x,hu,hr⟩ := hc.cut
  cases hr with
  | @cons _ y _ _ _ ha hf _ =>
    have hh := hu.append (Run.single ha hf)
    refine ⟨⟨x.stock,u,a'::v,h,?_⟩,⟨y.stock,u++[a'],v,by simpa using h,?_⟩⟩
    · rw [← hf.1]
      exact hu
    rw [← hf.2.1]
    exact hh

end Seen
end VASS.Ordinary.Raw.Terminal.Outer
