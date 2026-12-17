import Proofs.Upper.PositionFlow.At

/-! The sum of all negative parts is at most the letter bound times
the covered length. Free entry stock pays this with room to spare. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset Edits Linear.Edit
open scoped Classical

variable {d k h t p q r L M R B H m n P N C : ℕ} {I J K U : Type}
    {G w y z : List (Arc d)} {S : Finset (Fin d)} {E : Band} {X : Place d}
    {D : K → Shorten.Slot d I} {A : I → U → ℤ} {V : K → ℕ}
    {W : Shorten.Inventory d K U} {Y : K → ℕ → Place d} {b : List (I → ℤ)}
    {a a' : K} {i : Fin d} {j : I} {c : I → ℤ} {e : Pattern d}
    {F : Shorten.Slot d I} {v : List (Arc d)} {g : Arc d → ℤ}
    {x : Row d}

theorem requirement (hw : ∀ e ∈ X.pool, e.Valid G S m B) (hv : BoundUpdates G L)
    (i : Fin d) :
    (∑ u, max 0 (-(effect ((X.items.get u).word G S) i : ℝ))) ≤
      ((covered X.pool * L : ℕ) : ℝ) := by
  rw [← Place.length_sum hw,Nat.cast_mul,Nat.cast_sum,sum_mul]
  refine sum_le_sum fun u _ => ?_
  have h := effect_bound (hw _ (offered X u)).word.2.2.trace.subset i L
    (fun a ha => hv a ha i)
  refine max_le (by positivity) ((neg_le_abs _).trans ?_)
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact_mod_cast h

variable [Fintype K] [Fintype I]

omit [Fintype K] [Fintype I] in
theorem dated_input (D : K → Shorten.Slot d I) (u : Index h Y b) (ai : K × Fin d) :
    (items h D Y b u).input ai = max 0 (-stock (lots h D Y b u) ai) := by
  rcases u with ⟨_,_,_⟩|_ <;> rfl

theorem Table.enough (hc : Table E k h D A W V Y b) (ht : t < h) (a : K) (i : Fin d) :
    left (items h D Y b) (fun _ => 1) t (a,i) ≤ (flow E D W Y).input t (a,i) := by
  simp only [left,one_mul,dated_input]
  have he := stock_sum ht D Y b a i (fun r => max 0 (-r)) (by simp)
  refine he.le.trans ?_
  simp only [flow,incoming,Place.incoming]
  split
  · next hi =>
    have h := hc.chains a
    have hs := h.supply t
    refine (requirement hs.valid h.graph.updates i).trans ?_
    have hn : covered (Y a t).pool * E.edge ≤ E.budget :=
      Nat.mul_le_mul_right _ (hs.le.trans (E.short _ _))
    have hx := (h.ready t).high hi
    exact_mod_cast (show ((covered (Y a t).pool * E.edge : ℕ) : ℤ) ≤
      E.entry (initial (D a)) (W.word a) t i by omega)
  simp

theorem Table.balance (hc : Table E k h D A W V Y b) (ht : t < h) (a : K) (i : Fin d) :
    right (items h D Y b) (fun _ => 1) t (a,i) - left (items h D Y b) (fun _ => 1) t (a,i) =
      (flow E D W Y).output t (a,i) - (flow E D W Y).input t (a,i) := by
  simp only [right,left,one_mul,← sum_sub_distrib]
  refine Eq.trans (b := ∑ u, if (items h D Y b u).time = t then
    stock (lots h D Y b u) (a,i) else 0) (sum_congr rfl ?_) ?_
  · intro u _
    split
    · exact sub_eq_of_eq_add' ((hc.valid u).1.stock (a,i))
    exact sub_self _
  have he := stock_sum ht D Y b a i id rfl
  simp only [id_eq] at he
  rw [he]
  simp only [flow,incoming,outgoing,Place.incoming,Place.outgoing]
  split
  · next hi =>
    rw [Int.cast_add,add_sub_cancel_left]
    have hs := ((hc.chains a).supply t).valid
    simpa only [reading_change,Int.cast_sum] using
      congrArg (Int.cast : ℤ → ℝ) (Place.reading_sum hs (fun e => e.change i))
  simp

theorem Table.fits (hc : Table E k h D A W V Y b) :
    (flow E D W Y).Fits h (sites Y) (items h D Y b) (fun _ => 1) (cap E V) := by
  refine ⟨Nat.cast_nonneg _,?_,?_,?_,?_⟩
  · rintro t _ ⟨a,i⟩
    obtain ⟨hl,hr⟩ := (hc.chains a).cap t i
    have hv : V a ≤ ∑ a, V a := single_le_sum (f := V) (fun _ _ => Nat.zero_le _) (mem_univ a)
    simp only [flow,cap]
    constructor
    · exact_mod_cast (hl.trans (Int.ofNat_le.mpr (hv.trans (Nat.le_add_right ..))))
    exact_mod_cast (hr.trans (Int.ofNat_le.mpr (Nat.add_le_add_right hv E.budget)))
  · rintro t _ ⟨a,i⟩ hi
    rw [mem_sites] at hi
    simp [flow,incoming,Place.incoming,hi]
  · rintro t ht ⟨a,i⟩
    exact hc.enough ht a i
  rintro t ht ⟨a,i⟩
  linarith only [hc.balance ht a i]

end VASS.Ordinary.Travel.Pricing.Tiles
