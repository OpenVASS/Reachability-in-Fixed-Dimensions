import Proofs.Upper.Visits.Exception

namespace VASS.Linear.Ordered.Visits

variable {X J T : Type} {d s c M : ℕ} {V : Visits X J T d s c}
    [Fintype X] {w : X → ℝ} {n : Fin s → Fin c → ℝ} {z : Fin (s+1) → Stock d} {R : ℝ}

def spot {u m : ℕ} (k : Fin u) (v : Stock m) (j : Fin u) := if j = k then v else 0

theorem spot_nonneg {u m : ℕ} (k : Fin u) {v : Stock m} (hv : ∀ i, 0 ≤ v i) :
    ∀ j i, 0 ≤ spot k v j i := by
  intro j i;unfold spot;split
  · exact hv i
  · exact le_rfl

theorem spot_keep {u m : ℕ} (k : Fin u) (v : Fin u → Stock m) :
    ∀ j, spot k (v k) j = 0 ∨ spot k (v k) j = v j := by
  intro j;unfold spot;split
  · rename_i e;right;rw [e]
  · exact .inl rfl

def single {u : ℕ} (i j : Fin u) : ℝ := if j = i then 1 else 0

theorem single_nonneg {u : ℕ} (i j : Fin u) : 0 ≤ single i j := by
  unfold single;split <;> simp

theorem sample_of_equal {I K U : Type} [Fintype I] {L : K → I → ℤ} {O : U → I → ℤ}
    {x y : I → ℝ} {p : K → ℝ} (hc : Cut O x y)
    (he : ∀ j, evaluate (L j) y = p j) : Sample L O x p 0 :=
  ⟨y,hc,fun j => by rw [he j,sub_self,abs_zero]⟩

theorem count_effect (hv : V.Valid M) (k : Fin s) (b : Fin s → Fin c → ℝ) :
    ∀ j, evaluate (V.equations j) (pack 0 (spot k (b k)) 0) =
      liftAt V.frame k (V.gain b k) j := by
  refine single_effect hv _ _ (gain_mem hv b k) (fun j => evaluate_zero _) ?_ ?_ ?_ ?_
  · funext i;simp [project,evaluate_zero]
  · funext i;simp [project,evaluate_zero]
  · funext i;simp [defect,gain,spot]
  · intro l hl;funext i;simp [defect,gain,spot,hl]

theorem counts_probe (hv : V.Valid M) (k : Fin s) (a : Fin c) :
    Probe V.equations V.outputs (liftAt V.frame k (liftRow (V.column k a))) := by
  let b : Fin s → Fin c → ℝ := fun _ => single a
  have hn := spot_nonneg k (single_nonneg a)
  refine ⟨pack 0 (spot k (b k)) 0,pack_nonneg (fun _ => le_rfl) hn (fun _ _ => le_rfl),
    pack_weak hn (fun _ _ => le_rfl),?_⟩
  have he : V.gain b k = liftRow (V.column k a) := by
    funext i;simp [gain,b,single,ite_mul,liftRow]
  rw [← he];exact count_effect hv k b

theorem Design.load (h : V.Design w n z R) (hv : V.Valid M) (k : Fin s) :
    Sample V.equations V.outputs (pack w n z) (liftAt V.frame k (V.gain n k)) 0 :=
  sample_of_equal (h.cut (zero_cut h.exterior.1) (spot_keep k n) (fun _ => .inl rfl))
    (count_effect hv k n)

end VASS.Linear.Ordered.Visits
