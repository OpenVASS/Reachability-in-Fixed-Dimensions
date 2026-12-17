import Proofs.Upper.Strip.Levels

/-! Forget all but one counter in the trace. At each source the
old marking certifies a finite address for that reading. A shortened
trace is used only to bound the displacement of this coordinate. -/

namespace VASS.Ordinary.Raw.Plane

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c : List (Arc d)}
variable {j l : Fin d} {a : Arc d}

def point (i : Fin d) (y : Config d) := (y.pc,y.stock i)

def step (G : List (Arc d)) (x : Config d) (i : Fin d) (B : ℕ)
    (s : ℕ × ℕ) (a : Arc d) (t : ℕ × ℕ) :=
  a ∈ G ∧ ∃ y z, a.Fires y z ∧ Located G x y ∧ point i y = s ∧ point i z = t ∧
    ∃ j, Parallel G j i ∧ y.stock j < B

theorem Strip.trace (hs : Strip G y w i B) (hw : Run G y w z) (hr : ReachControl G z.pc y.pc)
    (hy : Located G x y) :
    Trace (step G x i B) (point i y) w (point i z) := by
  induction hw with
  | nil => exact .nil _
  | @cons y t z a w ha hf hw ih =>
    have he := hs [] _ y rfl (List.cons_ne_nil _ _) (.nil _)
    have hr' : ReachControl G t.pc y.pc :=
      ReachControl.trans ⟨_,hw.walk⟩ hr
    have hm := hy.next (.single ha hf) hr'
    have h₁ : ReachControl G z.pc t.pc :=
      hr.trans ⟨_,(Run.single ha hf).walk⟩
    refine .cons ⟨ha,y,t,hf,hy,rfl,rfl,he⟩ (ih ?_ h₁ hm)
    rintro u v b rfl hn hu
    exact hs (a::u) v b rfl hn (.cons ha hf hu)

theorem address (s : Trace.Active (step G x i B)) :
    ∃ y j, point i y = s.val ∧ Located G x y ∧ y.pc ∈ (G.map Arc.src).toFinset ∧
      Parallel G j i ∧ y.stock j < B := by
  obtain ⟨a,_,ha,y,_,hf,h,he,_,j,hj,hb⟩ := s.property
  exact ⟨y,j,he,h,List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,hf.1.symm⟩),hj,hb⟩

theorem trim {s t : ℕ × ℕ} (hw : Trace (step G x i B) s w t) :
    ∃ u, Trace (step G x i B) s u t ∧ u.length ≤ G.length*(d*B) := by
  classical
  choose y j he hl hp hj hb using (address (G := G) (x := x) (i := i) (B := B))
  let Q := (G.map Arc.src).toFinset
  let key : Trace.Active (step G x i B) → Q × Fin d × Fin B :=
    fun s => (⟨_,hp s⟩,j s,⟨_,hb s⟩)
  have hinj : Function.Injective key := by
    intro a b e
    have hpc : (y a).pc = (y b).pc := congrArg (fun z => z.1.val) e
    have hrow : j a = j b := congrArg (fun z => z.2.1) e
    have ht : (y a).stock (j a) = (y b).stock (j b) := congrArg (fun z => z.2.2.val) e
    have hm := (hj a).agree (hl a) (hl b) hpc (ht.trans (congrArg (y b).stock hrow.symm))
    exact Subtype.ext ((he a).symm.trans ((Prod.ext hpc hm).trans (he b)))
  obtain ⟨u,hu,hl⟩ := hw.trim key hinj
  refine ⟨u,hu,hl.trans ?_⟩
  simp only [Q,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
  exact Nat.mul_le_mul_right _ (by simpa using List.toFinset_card_le (G.map Arc.src))

end VASS.Ordinary.Raw.Plane
