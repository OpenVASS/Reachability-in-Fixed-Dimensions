import Statements.Pool
import Proofs.Upper.Conic.Theorem
import Proofs.Upper.Approximate.Theorem

namespace VASS.Ordinary.Travel.Pool

open Linear Linear.Ordered Finset

variable {d n L V M E p K B U N D : ℕ} {G H w u r b : List (Arc d)}
    {S : Finset (Fin d)} {x : Row d} {v : Stock d} {P : Pool d n}

def Short (G : List (Arc d)) (S : Finset (Fin d)) (p : ℕ) (x : Row d)
    (B V K U E : ℕ) (c : Stock d) :=
  ∃ b w, Block G S B b ∧ liftRow (effect b) = c ∧ Return G S S (clipped x (V*U)) p w ∧
    w.length ≤ U ∧ ∀ i, E * (effect w i - K*effect b i).natAbs ≤ K*V

theorem clip (hw : Return G S S x p w) (hv : BoundUpdates G V) (hu : w.length ≤ U) :
    Return G S S (clipped x (V*U)) p w := by
  refine ⟨hw.trace,?_,hw.zero⟩
  rintro a b rfl i hi
  have h₁ := hw.legal a b rfl i hi
  have h₂ := effect_bound (List.append_subset.mp hw.trace.subset).1 i V (fun _ ha => hv _ ha i)
  have h₃ := Nat.mul_le_mul_left V hu
  rw [List.length_append,mul_add,Nat.mul_comm V a.length] at h₃
  unfold clipped
  omega

theorem excess (hp : w.Perm (copies b K ++ r)) (he : E*r.length ≤ K)
    (hr : r ⊆ G) (hv : BoundUpdates G V) (i : Fin d) :
    E * (effect w i - K*effect b i).natAbs ≤ K*V := by
  rw [effect_perm hp,effect_append,effect_copies,add_sub_cancel_left]
  refine (Nat.mul_le_mul_left _ (effect_bound hr i V (fun _ ha => hv _ ha i))).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ he

theorem flatten {A : Stock d → Prop} (ws : List (List (Arc d)))
    (ha : ∀ b ∈ ws, A (liftRow (effect b))) :
    Conic A (liftRow (effect ws.flatten)) := by
  induction ws with
  | nil =>
    have e : liftRow (effect ([] : List (Arc d))) = 0 := by ext;simp [liftRow]
    exact e.symm ▸ Conic.zero A
  | cons w ws ih =>
    have e : liftRow (effect (w::ws).flatten) =
        liftRow (effect w) + liftRow (effect ws.flatten) := by
      ext
      simp [liftRow,effect_append]
    rw [e]
    exact (Conic.single (ha w List.mem_cons_self)).add
      (ih fun b hb => ha b (List.mem_cons_of_mem _ hb))

theorem options (hl : G.length ≤ L) (hv : BoundUpdates G V)
    (hx : ∀ i ∈ S, x i ≤ M ∨ (cutoff d L V M E : ℤ) ≤ x i)
    (ho : Offers G S p x v) :
    Conic (Short G S p x (pieceSize d L V M) V (multiplier d L V M E)
      (pieceSize d L V M + returnSize d L V M E) E) v := by
  refine Conic.trans ho ?_
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨_,bs,r,hb,he,hr,_,hs⟩ := approximate_return G p w S S x L V M E hl hv
    (Subset.refl _) hw hx
  rw [effect_perm hb]
  apply flatten
  intro b hm
  obtain ⟨h,u,hu,hu',hp⟩ := hs b hm
  have hh := hu'.trans (Nat.le_add_left _ (pieceSize d L V M))
  exact ⟨b,u,{h with sub := h.sub.trans hw.trace.subset},rfl,clip hu hv hh,hh,
    excess hp he (hr.trans hw.trace.subset) hv⟩

end VASS.Ordinary.Travel.Pool
