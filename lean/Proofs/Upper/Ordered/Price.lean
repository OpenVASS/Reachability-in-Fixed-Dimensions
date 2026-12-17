import Proofs.Upper.Ordered.Report
import Proofs.Upper.Ordered.Counts

namespace VASS.Ordinary

open Linear Linear.Ordered

variable {d s c N E D q V : ℕ} {G w : List (Arc d)}
    {P : Interval d s c} {f : Fin s → Fin d → ℤ} {Q : ℝ}

theorem CoversCycles.nonnegative {k : Fin s} (h : CoversCycles G (P.column k) D)
    (hd : 0 < D) (hp : Report P f N Q) : CycleNonnegative G (f k) := by
  intro u hu
  obtain ⟨a,ha⟩ := h u hu
  have he : 0 ≤ (D : ℤ)*cost (f k) u := by
    have hh := hp.cycles k a
    simp only [charge,ha] at hh
    unfold cost pairing
    rw [Finset.mul_sum]
    apply hh.trans
    exact (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _).le
  exact nonneg_of_mul_nonneg_right he (by exact_mod_cast hd)

theorem abs_to_nat {a : ℤ} {b : ℕ} (h : |(a : ℝ)| ≤ b) : a.natAbs ≤ b := by
  have he : |a| ≤ (b : ℤ) := by exact_mod_cast h
  rw [← Int.natCast_natAbs] at he
  exact_mod_cast he

theorem entry_value {k : Fin s} {x : Config d} (hp : Report P f N Q)
    (he : ∀ i, |(x.stock i : ℝ) - P.stock k i| ≤ (E : ℝ)) (hq : Q ≤ (q : ℝ)) :
    (Linear.read (f k) x.stock).natAbs ≤ q + d*(N*E) := by
  have ha := abs_price_sum (hp.bound k) he
  rw [Fintype.card_fin] at ha
  have hg := (hp.entry k).trans hq
  apply abs_to_nat
  have eq : (Linear.read (f k) x.stock : ℝ) =
      evaluate (f k) (P.stock k) + ∑ i, (f k i : ℝ)*((x.stock i : ℝ) - P.stock k i) := by
    simp only [Linear.read,Int.cast_sum,Int.cast_mul,Int.cast_natCast,evaluate,
      mul_sub,Finset.sum_sub_distrib]
    ring
  rw [eq]
  apply (abs_add_le ..).trans
  have hu := add_le_add hg ha
  simpa only [Nat.cast_add,Nat.cast_mul,mul_assoc] using hu

theorem erased_value {k : Fin s} (hp : Report P f N Q)
    (he : Erased G w (P.gain k)) (hq : Q ≤ (q : ℝ))
    (hb : ∀ a ∈ G, (pairing (f k) a.change).natAbs ≤ V) :
    (cost (f k) w).natAbs ≤ G.length*V + q := by
  obtain ⟨r,cs,hr,hs,hl,_,hcs⟩ := he
  have ht : |evaluate (f k) (P.gain k)| ≤ (q : ℝ) := by
    rw [abs_of_nonneg (hp.load k).1]
    exact (hp.load k).2.trans hq
  rw [show P.gain k = liftRow (effect cs.flatten) from funext hcs,evaluate_lift] at ht
  have hc : (cost (f k) cs.flatten).natAbs ≤ q := abs_to_nat ht
  rw [cost_perm _ hr,cost_append]
  exact (Int.natAbs_add_le ..).trans
    (Nat.add_le_add ((cost_bound hs hb).trans (Nat.mul_le_mul_right _ hl)) hc)

theorem price_visit : PriceVisit := by
  intro d s c P f N Q k G w x y V D E q hp h hv hd hc he hl hq
  have hn := hc.nonnegative hd hp
  have hb (a : Arc d) (ha : a ∈ G) : (pairing (f k) a.change).natAbs ≤ d*(N*V) := by
    have h₀ := sum_abs_le (M := N*V) (fun i => f k i * a.change i) Finset.univ
      (fun i => by rw [Int.natAbs_mul];exact Nat.mul_le_mul (hp.bound k i) (hv a ha i))
    rw [Finset.card_univ,Fintype.card_fin] at h₀
    exact h₀
  have hx := entry_value (x := x) hp hl hq
  have hy := erased_value hp he hq hb
  have hz := Int.natAbs_add_le (Linear.read (f k) x.stock) (cost (f k) w)
  rw [← h.cost_eq] at hz
  refine ⟨hn,?_⟩
  intro u v z hu hr
  apply (hn.box h hb u v z hu hr).trans
  unfold visitBox
  omega

end VASS.Ordinary
