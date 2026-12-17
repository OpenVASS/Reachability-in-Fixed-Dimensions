import Proofs.Upper.ResidueStops.Stop

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered

variable {d n k p q r L V h s U B E D S : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {J W : Finset (Fin d)} {A : Chunk d} {a : Arc d}
  {t us vs : List (Site d)} {Y : Site d} {j : Check d} {e b : List (Event d)}
  {R : List (Arc d) → Site d → Prop}

namespace Register

open Access
noncomputable section

variable {hd : 0 < D} {g : Digits d D} {f : Check d → Site d}

theorem Stops.imp {P : List (Arc d) → Site d → Prop} (h : Stops G p w q t P)
    (ht : ∀ u Y, P u Y → R u Y) : Stops G p w q t R := by
  induction h generalizing R with
  | nil => exact .nil ..
  | edge ha _ ih => exact .edge ha (ih fun u Y => ht (_::u) Y)
  | stop hp hy _ ih => exact .stop hp (ht _ _ hy) (ih ht)

theorem code (ht : Stops G p w r t R) (hd : 0 < D) (S : ℕ) (g : Digits d D) :
    ∃ q e f, Coded G hd S p w r t R g q e f := by
  induction ht generalizing g with
  | nil p R =>
    let f (_ : Check d) : Site d := ⟨G,∅,p,0,0,∅⟩
    refine ⟨_,[],f,original_pack p g,.nil _,rfl,rfl,.nil,by simp,by simp,by simp,?_⟩
    intro u j v hu
    simp at hu
  | @edge a q w t R ha _ ih =>
    obtain ⟨_,_,_,h⟩ := ih (shift hd a g)
    exact ⟨_,_,_,h.edge_step ha⟩
  | stop hp hy _ ih =>
    obtain ⟨q,_,_,h⟩ := ih g
    exact ⟨q,h.stop_step hp hy⟩

theorem dated (ht : Dated G W L x w y t) :
    Stops G x.pc w y.pc t (fun u Y => ∀ i, Y.old i = marking x i + effect u i) := by
  induction ht with
  | nil => exact .nil ..
  | @edge x y z a w t ha hf _ ih =>
    rw [hf.1]
    rw [hf.2.1] at ih
    apply Stops.edge ha
    apply ih.imp
    intro u Y hy i
    rw [hy,effect_cons]
    change (y.stock i : ℤ) + _ = (x.stock i : ℤ) + _
    rw [hf.2.2,add_assoc]
  | stop _ _ _ hp hx _ ih => exact .stop hp (by simp [hx]) ih

end
end Register

theorem residue_stops : ResidueStops := by
  intro d G W L S D x y w t hd ht
  obtain ⟨_,_,_,he⟩ := Register.code (Register.dated ht) hd S (fun _ => ⟨0,hd⟩)
  refine ⟨_,he.printed,?_⟩
  intro u j v hu i
  exact (he.atStop u j v hu i).trans
    (congrArg (fun z => marking x i + z i) (effect_relabel _ _))

end VASS.Ordinary.Raw.Terminal
