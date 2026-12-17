import Proofs.Upper.Line.Thin
import Proofs.Upper.Depth.Trace

/-! At a shallow cut one low active stock and the control uniquely
determine the marking on the designated affine line. This remains
true for the reversed traversal. -/

namespace VASS.Ordinary.Raw.Line

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c a h : List (Arc d)} {cs : List (List (Arc d))}

def Inside (G : List (Arc d)) (B : ℕ) (x : Config d) :=
  ∀ i, ¬Silent G i → B ≤ x.stock i

theorem Inside.reverse (h : Inside G B x) : Inside (back G) B x :=
  fun i hi => h i (fun e => hi e.reverse)

def Shallow (G : List (Arc d)) (x : Config d) (B : ℕ)
    (y : Config d) (a : Arc d) (z : Config d) :=
  a ∈ G ∧ a.Fires y z ∧ ¬Inside G B y ∧ (∃ u, Run G x u y) ∧ ReachControl G y.pc x.pc

theorem Shallow.run (h : Trace (Shallow G x B) y w z) : Run G y w z := by
  induction h with
  | nil => exact .nil _
  | cons ha _ ih => exact .cons ha.1 ha.2.1 ih

theorem low (s : Trace.Active (Shallow G x B)) :
    ∃ i, ¬Silent G i ∧ s.val.stock i < B := by
  obtain ⟨_,_,_,_,h,_⟩ := s.property
  unfold Inside at h
  push Not at h
  exact h

theorem address (s : Trace.Active (Shallow G x B)) :
    s.val.pc ∈ (G.map Arc.src).toFinset := by
  obtain ⟨a,_,ha,hf,_⟩ := s.property
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,hf.1.symm⟩)

theorem trim (hg : Thin G) (hw : Trace (Shallow G x B) x w y) :
    ∃ u, Run G x u y ∧ u.length ≤ G.length*(d*B) := by
  classical
  choose i hi hb using (low (G := G) (x := x) (B := B))
  let Q := (G.map Arc.src).toFinset
  let key : Trace.Active (Shallow G x B) → Q × Fin d × Fin B :=
    fun s => (⟨s.val.pc,address s⟩,i s,⟨s.val.stock (i s),hb s⟩)
  have hinj : Function.Injective key := by
    intro a b e
    obtain ⟨_,_,_,_,_,⟨u,hu⟩,hr⟩ := a.property
    obtain ⟨_,_,_,_,_,⟨v,hv⟩,_⟩ := b.property
    have hp : a.val.pc = b.val.pc := congrArg (fun z => z.1.val) e
    have he : i a = i b := congrArg (fun z => z.2.1) e
    have ht : a.val.stock (i a) = b.val.stock (i b) := congrArg (fun z => z.2.2.val) e
    exact Subtype.ext (hg.config (hi a) hr hu hv hp (ht.trans (congrArg b.val.stock he.symm)))
  obtain ⟨u,hu,hl⟩ := hw.trim key hinj
  refine ⟨u,Shallow.run hu,hl.trans ?_⟩
  simp only [Q,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
  exact Nat.mul_le_mul_right _ (by simpa using List.toFinset_card_le (G.map Arc.src))

theorem first {z : Config d} (hw : Run G y w z) (hx : ∃ u, Run G x u y)
    (hr : ReachControl G z.pc x.pc) (B : ℕ) :
    ∃ u v a, Trace (Shallow G x B) y u a ∧ Run G a v z ∧ (Inside G B a ∨ a = z) := by
  induction hw with
  | nil => exact ⟨[],[],_,.nil _,.nil _,.inr rfl⟩
  | @cons y t z a w ha hf hw ih =>
    by_cases hh : Inside G B y
    · exact ⟨[],_,_,.nil _,.cons ha hf hw,.inl hh⟩
    obtain ⟨r,hx⟩ := hx
    obtain ⟨u,v,b,hu,hv,hb⟩ := ih ⟨_,hx.append (.single ha hf)⟩ hr
    have ht : ReachControl G y.pc z.pc := ⟨_,(Run.cons ha hf hw).walk⟩
    exact ⟨a::u,v,b,.cons ⟨ha,hf,hh,⟨_,hx⟩,ht.trans hr⟩ hu,hv,hb⟩

theorem approach (hg : Thin G) (hw : Run G x w y) (hr : ReachControl G y.pc x.pc) (B : ℕ) :
    ∃ u v z, Run G x u z ∧ u.length ≤ G.length*(d*B) ∧ Run G z v y ∧
      (Inside G B z ∨ z = y) := by
  obtain ⟨u,v,z,hu,hv,hz⟩ := first hw ⟨[],.nil _⟩ hr B
  obtain ⟨u',hu',hl⟩ := trim hg hu
  exact ⟨u',v,z,hu',hl,hv,hz⟩

end VASS.Ordinary.Raw.Line
