import Statements.LineChart
import Proofs.Upper.Axial.Choose

/-! A linear identity on the simple cycles has an additive error
on walks bounded by its error on a simple path. -/

namespace VASS.Ordinary.Raw.Chart

open Linear Linear.Grouping Linear.Ordered
variable {d L M N B D E R p q : ℕ}
    {G H w u v : List (Arc d)} {i j k l : Fin d} {J : Journey d}
    {π : Raw.Price d} {x y z f : Row d} {A : Axis d} {C : Chart d}
    {a b s t : ℤ}

def error (f : Row d) (i j l : Fin d) (a b s t : ℤ) (w : List (Arc d)) :=
  a * effect w l - (b * effect w j + s * effect w i + t * cost f w)

theorem add : error f i j l a b s t (u++v) =
    error f i j l a b s t u + error f i j l a b s t v := by
  simp only [error,effect_append,cost_append]
  ring

theorem erase (hw : Walk G p w q)
    (h : ∀ c, SimpleCycle G c → error f i j l a b s t c = 0) :
    ∃ r, Walk G p r q ∧ r.length ≤ G.length ∧
      error f i j l a b s t w = error f i j l a b s t r := by
  obtain ⟨r,cs,hr,hs,hc,hp⟩ := cycle_erasure _ _ _ _ hw
  have hz : error f i j l a b s t cs.flatten = 0 := by
    clear hp
    induction cs with
    | nil => simp [error]
    | cons c cs ih =>
      rw [List.flatten_cons,add,h _ (hc _ List.mem_cons_self),zero_add]
      exact ih fun _ he => hc _ (List.mem_cons_of_mem _ he)
  refine ⟨r,hr,hr.length_le hs.of_append_left,?_⟩
  have he : error f i j l a b s t w = error f i j l a b s t (r++cs.flatten) := by
    rw [error,effect_perm hp,cost_perm _ hp];rfl
  rw [he,add,hz,add_zero]

def bound (L : ℕ) := L*(L*L)+(L*(L*L)+L*(L*L)+L*Axis.rawSize L)

theorem estimate (hd : d ≤ L) (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hf : ∀ j, (f j).natAbs ≤ L)
    (ha : a.natAbs ≤ L) (hb : b.natAbs ≤ L) (hs : s.natAbs ≤ L) (ht : t.natAbs ≤ L)
    (h : ∀ w, SimpleCycle G w →
      a * effect w l = b * effect w j + s * effect w i + t * cost f w)
    (hw : Walk G p w q) :
    (error f i j l a b s t w).natAbs ≤ bound L := by
  obtain ⟨r,hr,hr',he⟩ := erase hw (f := f) (i := i) (j := j) (l := l)
    (a := a) (b := b) (s := s) (t := t) (fun _ e => sub_eq_zero.mpr (h _ e))
  have hm (i) := (effect_bound hr.subset i L (fun _ e => hv _ e i)).trans
    (Nat.mul_le_mul_right _ (hr'.trans hl))
  have hc : (cost f r).natAbs ≤ Axis.rawSize L :=
    (pairing_bound hf hm).trans (Nat.mul_le_mul_right _ hd)
  rw [he,error]
  unfold bound
  apply (Int.natAbs_sub_le ..).trans
  refine Nat.add_le_add ?_ ((Int.natAbs_add_le ..).trans
    (Nat.add_le_add ((Int.natAbs_add_le ..).trans (Nat.add_le_add ?_ ?_)) ?_))
  · rw [Int.natAbs_mul];exact Nat.mul_le_mul ha (hm _)
  · rw [Int.natAbs_mul];exact Nat.mul_le_mul hb (hm _)
  · rw [Int.natAbs_mul];exact Nat.mul_le_mul hs (hm _)
  · rw [Int.natAbs_mul];exact Nat.mul_le_mul ht hc

open Bounds

theorem allowance : Within (elementaryFamily id) bound := by
  have h := elementary_start (id : ℕ → ℕ)
  have ht := h.mul (h.mul h)
  exact ht.add ((ht.add ht).add (h.mul (h.mul ht)))

end VASS.Ordinary.Raw.Chart
