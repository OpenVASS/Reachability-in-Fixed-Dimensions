import Proofs.Upper.RankSchedule.Head
import Proofs.Upper.MixedRoute.Original
import Proofs.Upper.MixedPair.Original

/-! An original visit at the rank cap can use a prescribed affine level.
The physical number of counters need not equal the cap. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Plane

open Budget Linear Linear.Ordered Linear.Grouping Pair

variable {d r L K B M : ℕ} {F : Journey d}

def Into (r : ℕ) (F : Journey d) (L K : ℕ) :=
  ∃ Z H, Refines Z F ∧ Framed Z H K ∧
    ((dimension H = r+1 ∧ Positive H ∧ LocalBound Z (Head.entry L)) ∨ dimension H = r)

def Offer (r b : ℕ) (e : Entry) (F : Journey d) :=
  ∀ M s K, e.test ≤ s → s ≤ K →
    Into r F e.initial (elementary b (e.initial+K)) ∨ Provides F M s K

theorem Into.mono (h : Into r F L K) (hk : K ≤ M) : Into r F L M := by
  obtain ⟨Z,H,hz,hf,ht⟩ := h
  exact ⟨Z,H,hz,hf.enlarge hk,ht⟩

theorem at_entry (hu : Used F L) (hl : Level (cycleSpace F.graph) L F.start.stock) :
    Framed F (cycleSpace F.graph) (Head.entry L) := by
  obtain ⟨S,hs,he⟩ := hu.small
  obtain ⟨z,hz,hv⟩ := hl
  have le : L ≤ Head.entry L := by unfold Head.entry; omega
  exact ⟨hu.enlarge le,le_rfl,
    ⟨S,fun f hf i => (hs _ hf i).trans (by unfold Head.entry; omega),he⟩,
    z,fun i => (hz i).trans (by exact_mod_cast le),hv⟩

theorem price_drop : ∃ b, ∀ {d r L B M : ℕ} (F : Journey d),
    d ≤ L → Used F L → cycleRank F.graph = r+2 →
    Level (cycleSpace F.graph) L F.start.stock → Positive (cycleSpace F.graph) →
    OnePrice F B M → Into r F L (elementary b (Head.entry L + (B+M))) := by
  obtain ⟨b,hb⟩ := frame_drop
  refine ⟨b,?_⟩
  rintro d r L B M F hd hu h hl hp ⟨f,ha,hf,hs,hm⟩
  obtain ⟨Z,H,hz,hZ,_,hk⟩ := hb F (cycleSpace F.graph) f (Head.entry L) (B+M)
    (by unfold Head.entry; omega) (at_entry hu hl) hp ha
    (fun i => (hf i).trans (Nat.le_add_right ..)) hs
    (fun u v y e g => (hm u v y e g).trans (Nat.le_add_left ..))
  unfold cycleRank at h
  refine ⟨Z,H,hz,hZ,?_⟩
  rcases hk with ⟨he,hp,hl⟩ | he
  · exact .inl ⟨by omega,hp,hl⟩
  exact .inr (by omega)

def Split (r : ℕ) (F : Journey d) (L B : ℕ) :=
  let K := L*Store.width B
  ∃ s : Chain d, Chain.Ready K s ∧ s.Represents F.graph F.start F.finish ∧
    Chain.above (r+2) s = 0 ∧ s.size ≤ 2*K+1

theorem early_split (hu : Used F L) (h : cycleRank F.graph = r+2)
    (hp : ∃ z ∈ cycleSpace F.graph, Available Finset.univ z) (i : Fin d)
    (hl : Limited F.graph F.start F.word i B) : Split r F L B := by
  have box : Store.InBox F.graph (Eliminate.unit i) B F.start F.word := by
    intro u v y e g
    simpa only [Eliminate.read_unit,Int.natAbs_natCast] using hl u v y e g
  have ha : Active (cycleSpace F.graph) (Eliminate.unit i) := by
    obtain ⟨z,hz,hpos⟩ := hp
    refine ⟨z,hz,?_⟩
    change evaluate (Visits.unitRow i) z ≠ 0
    rw [Visits.eval_unit]
    exact (hpos.2 i (Finset.mem_univ i)).ne'
  obtain ⟨Z,hz,_⟩ := frame_store _ _ _ _ hu box
  have hr : cycleRank Z.graph < r+2 := by
    have hm := dim_le (hz.space _ le_rfl)
    have hh := ha.dimension_eq
    unfold cycleRank at *
    omega
  obtain ⟨s,hs,hg,he⟩ := Chain.split_visit _ _ _ _ _ hz.used.run hz.used.length hz.used.updates
  refine ⟨s,hs,⟨hg.first.trans hz.refines.first,hg.last.trans hz.refines.last,?_,?_⟩,
    hg.rank _ hr,he.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hz.used.length) _)⟩
  · exact fun k hk => hg.rank _ (hr.trans (h ▸ hk))
  · exact fun x y k hg' => hz.refines.project x y k (hg.project x y k hg')

end VASS.Ordinary.Raw.Terminal.Mixed.Plane
