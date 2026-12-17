import Proofs.Upper.Depth.Lift
import Proofs.Upper.Depth.First

/-! Induct on the number of watched sites. At each recursive call
the revised start agrees with the old run on the remaining sites.
All other sites can pay the entire new length allowance. -/

namespace VASS.Ordinary.Depth

variable {d V A : ℕ} {G : List (Arc d)} {Q : Finset ℕ}

theorem common (hb : DataBound G Q V) (n : ℕ) (S : Finset (Fin d)) (hs : S.card = n)
    {x x' y : Config d} {w : List (Arc d)}
    (h : Run G x w y) (hp : Separate G x w S (peak Q.card V A n))
    (hx : view S x' = view S x)
    (hf : ∀ i ∉ S, A+V*length Q.card V A n ≤ x'.stock i) :
    ∃ u z, Run G x' u z ∧ z.pc = y.pc ∧ u.length ≤ length Q.card V A n ∧ Deep A z := by
  induction n generalizing x x' y S w with
  | zero =>
    obtain rfl := Finset.card_eq_zero.mp hs
    obtain ⟨u,hu,hl⟩ := shorten (empty_trace h) hb
    have he : u.length ≤ Q.card := by simpa using hl
    obtain ⟨z,hz,hc,ha⟩ := lift (M := A) hu hb hx (fun i hi =>
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ he) _).trans (hf i hi))
    exact ⟨u,z,hz,(agree hc).1,he,fun i => ha i (by simp)⟩
  | succ n ih =>
    let L := length Q.card V A n
    obtain ⟨j,hj,u,v,t,_,hu,hv,ht,hp'⟩ := first h (Finset.card_pos.mp (by omega)) hp
    obtain ⟨r,hr,hl⟩ := shorten hu hb
    rw [hs] at hl
    have hn : L+r.length ≤ length Q.card V A (n+1) := by
      rw [recurrence]
      unfold L
      omega
    have hc (i) (hi : i ∉ S) : (A+V*L)+V*r.length ≤ x'.stock i := by
      rw [Nat.add_assoc,← Nat.mul_add]
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hn) _).trans (hf i hi)
    obtain ⟨t',he,ht',ht''⟩ := lift hr hb hx hc
    have hk : (S.erase j).card = n := by rw [Finset.card_erase_of_mem hj,hs,Nat.succ_sub_one]
    have hg : Separate G t v (S.erase j) (peak Q.card V A n) :=
      fun i hi => (hp' i (Finset.mem_of_mem_erase hi)).lower (peak_step ..)
    have hw (i) (hi : i ∉ S.erase j) : A+V*L ≤ t'.stock i := by
      by_cases e : i = j
      · subst i
        rw [(agree ht').2 _ hj]
        apply le_trans _ ht
        rw [peak,Nat.mul_succ]
        unfold L
        omega
      exact ht'' i (fun g => hi (Finset.mem_erase.mpr ⟨e,g⟩))
    obtain ⟨s,z,hz,hq,hs',ha⟩ := ih _ hk hv hg (restrict ht' (Finset.erase_subset ..)) hw
    refine ⟨r++s,z,he.append hz,hq,?_,ha⟩
    rw [List.length_append,Nat.add_comm]
    exact (Nat.add_le_add_right hs' _).trans hn

end VASS.Ordinary.Depth
