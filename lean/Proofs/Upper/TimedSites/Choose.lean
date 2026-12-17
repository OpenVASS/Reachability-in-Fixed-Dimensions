import Proofs.Upper.TimedSites.Dates

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping Linear.Selection

variable {d n k L V h s U B E : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {J D W : Finset (Fin d)} {H : Space d} {A : Chunk d} {a : Arc d}
  {t us vs : List (Site d)} {Y : Site d} {m : Fin n → Stock d}

namespace Timed

variable {f : Fin n → List (Site d)}

variable {g : Fin n → Site d} {T : Finset (Fin n)} {b : Fin n → ℝ}

def keep (g : Fin n → Site d) (T : Finset (Fin n)) (i : Fin n) : List (Site d) :=
  if i ∈ T then [g i] else []

theorem length (g : Fin n → Site d) (T : Finset (Fin n)) :
    (gather (keep g T)).length = T.card := by
  rw [len]
  have h (k : Fin n) : (keep g T k).length = if k ∈ T then 1 else 0 := by
    unfold keep;split <;> rfl
  simp only [h,Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,Nat.cast_id]

theorem few (g : Fin n → Site d) (T : Finset (Fin n)) (i : Fin n) :
    (keep g T i).length ≤ 1 := by
  unfold keep;split <;> simp

theorem bills (he : ∀ i, (g i).move = rescale m b i) (hb : ∀ i ∉ T, b i = 0)
    (i : Fin n) : billSum (keep g T i) = rescale m b i := by
  by_cases hi : i ∈ T
  · simp [billSum,keep,hi,he]
  · simp [billSum,keep,hi,rescale,hb i hi]

theorem positions (hw : Run G x w y) {g : Fin w.length → Site d}
    (ht : ∀ k, Placed G W L x (w.take (k.val+1)) (g k)) (T : Finset (Fin w.length)) :
    Dated G W L x w y (gather (keep g T)) := by
  apply dates hw
  intro k Y hy
  by_cases hk : k ∈ T
  · have he : Y = g k := by simpa [keep,hk] using hy
    exact he.symm ▸ ht k
  · simp [keep,hk] at hy

section
variable {m' : Fin A.word.length → Stock d} {b' : Fin A.word.length → ℝ}

theorem choose (hl : G.length ≤ L) (hv : BoundUpdates G L) (ht : StackStock G H A m' E)
    (ha : ∀ i, 0 ≤ b' i) :
    ∃ g : Fin A.word.length → Site d,
      (∀ k, Placed G A.waiting L A.start (A.word.take (k.val+1)) (g k)) ∧
      ∀ k, (g k).move = rescale m' b' k := by
  choose z w hz hr he using ht.options
  refine ⟨fun k => ⟨G,A.waiting,(z k).pc,marking (z k),b' k • liftRow (effect (w k)),A.waiting⟩,
    fun k => ⟨ready (hr k) hl hv _ (ha k),List.Subset.refl _,⟨rfl,rfl⟩,_,hz k,rfl,rfl⟩,?_⟩
  intro k
  rw [rescale,← he k]

end
end Timed
end VASS.Ordinary.Raw.Terminal
