import Statements.Raw
import Proofs.Upper.Access.Cycles

namespace VASS.Ordinary.Raw

open Rounding

variable {d p q b t : ℕ} {I : Type} [Fintype I] {C : I → List (Arc d)}
    {G W T w u v : List (Arc d)} {x y z : Config d} {n m : I → ℕ} {S : Finset (Fin d)}

theorem volume_add (C : I → List (Arc d)) (n m : I → ℕ) (i : Fin d) :
    volume C (n+m) i = volume C n i + volume C m i := by
  simp [volume,add_mul,Finset.sum_add_distrib]

theorem Catalogue.tally (hc : Catalogue G C) (cs : List (List (Arc d)))
    (hs : ∀ c ∈ cs, SimpleCycle G c) :
    ∃ k : I → ℕ, (∀ a, k a ≤ cs.flatten.length) ∧
      ∀ i, volume C k i = effect cs.flatten i := by
  classical
  induction cs with
  | nil => exact ⟨0,fun _ => le_rfl,by simp [volume]⟩
  | cons c cs ih =>
    have h := hs c List.mem_cons_self
    obtain ⟨a,rfl⟩ := hc.covers _ h
    obtain ⟨k,hk,he⟩ := ih fun _ hm => hs _ (List.mem_cons_of_mem _ hm)
    let r (j : I) := if j = a then 1 else 0
    refine ⟨r+k,fun j => ?_,fun i => ?_⟩
    · rw [List.flatten_cons,List.length_append,Pi.add_apply]
      exact Nat.add_le_add (by unfold r;split;exact List.length_pos_iff.mpr h.2.1;omega) (hk j)
    · rw [volume_add,he,List.flatten_cons,effect_append]
      simp [volume,r]

theorem Catalogue.closed (hc : Catalogue G C) (hw : Walk G p w p) :
    ∃ k : I → ℕ, (∀ a, k a ≤ w.length) ∧ ∀ i, volume C k i = effect w i := by
  obtain ⟨cs,hs,hp⟩ := hw.cycles
  rw [hp.length_eq,effect_perm hp]
  exact hc.tally cs hs

theorem charge (hc : Catalogue G C) (hu : Walk G p u p) (hv : Walk G q v q)
    (hT : Walk G p T p) (t : ℕ)
    (hn : ∀ i, u.length+v.length+t*T.length ≤ n i) :
    ∃ m : I → ℕ, (∀ i, m i ≤ n i) ∧ ∀ j,
      volume C n j = effect u j + effect v j + (t : ℤ)*effect T j + volume C m j := by
  obtain ⟨r,hr,er⟩ := hc.closed hu
  obtain ⟨s,hs,es⟩ := hc.closed hv
  obtain ⟨k,hk,ek⟩ := hc.closed (hT.copies t)
  simp only [copies_length] at hk
  let z := r+s+k
  let m := n-z
  have hz : z+m = n := by
    funext i
    have h : z i ≤ n i :=
      le_trans (Nat.add_le_add (Nat.add_le_add (hr i) (hs i)) (hk i)) (hn i)
    exact Nat.add_sub_of_le h
  refine ⟨m,fun _ => Nat.sub_le ..,fun j => ?_⟩
  rw [← hz,volume_add]
  unfold z
  rw [volume_add,volume_add,er,es,ek,effect_copies]

end VASS.Ordinary.Raw
