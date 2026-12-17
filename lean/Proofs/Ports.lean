import Proofs.Consumer
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum

/-!
Physical interface at the cut between programs. There is one port for
each of the five live counters. Everything else is literally left untouched
by the suffix and therefore must already be zero at the cut.
-/

namespace VASS

abbrev Ports := Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit

variable {ι κ X : Type} {V : (X → ℕ) → Prop}

abbrev zeros (ι : Type) : Vec ι := fun _ => 0

def Frozen (f : Ports → ι) (x : Vec ι) := ∀ j, (¬ ∃ i, f i = j) → x j = 0

def showPool (f : Ports → ι) (x : Vec ι) := poolRead (x ∘ f)

theorem pool_zero {x : Vec Ports} (h : poolRead x = nilPool) : x = zeros _ := by
  simp only [poolRead,read4,read3,read2,pairRead,one,Function.comp_apply,nilPool,
    Prod.mk.injEq] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  funext j
  rcases j with (⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩) <;> assumption

theorem suffix_zero {f : Ports → ι} (hf : Function.Injective f)
    {p : Program Ports} {T : Action Pool} (h : Implements poolRead p.Run T)
    (x : Vec ι) :
    (p.map f).Run x (zeros _) ↔ Frozen f x ∧ T (showPool f x) nilPool := by
  have hp := (p.project hf).trans h
  constructor
  · intro e
    exact ⟨fun j hj => (p.frame hf e j hj).symm,hp.sound e⟩
  · rintro ⟨hz,he⟩
    obtain ⟨y,ey,hy⟩ := hp.full (a := x) he
    have hu := pool_zero (x := y ∘ f) hy
    suffices y = zeros _ by rwa [this] at ey
    funext j
    by_cases hj : ∃ i, f i = j
    · obtain ⟨i,rfl⟩ := hj
      exact congrFun hu i
    · exact (p.frame hf ey j hj).trans (hz j hj)

theorem pad_zero {f : ι → κ} (hf : Function.Injective f) (p : Program ι) :
    (p.map f).Run (zeros _) (zeros _) ↔ p.Run (zeros _) (zeros _) := by
  constructor
  · exact fun h => (p.project hf).sound h
  · intro e
    obtain ⟨y,hy,he⟩ := (p.project hf).full (a := zeros κ) e
    suffices y = zeros _ by rwa [this] at hy
    funext j
    by_cases hj : ∃ i, f i = j
    · obtain ⟨i,rfl⟩ := hj
      exact congrFun he i
    · exact p.frame hf hy j hj

/-- Precisely those exits of the prefix which can still satisfy all
frozen zero tests. No zero test is added to the prefix. -/
def Outputs (f : Ports → ι) (p : Program ι) (b : Pool) :=
  ∃ x, p.Run (zeros _) x ∧ Frozen f x ∧ showPool f x = b

theorem supply_of_prefix {d k r : ℕ} [Fintype ι] (size : Fintype.card ι ≤ d)
    {f : Ports → ι} (hf : Function.Injective f) (hr : 0 < r)
    (gen : ∀ c : ℕ, ∃ g : Word → Program ι, Printable (inputs k) g ∧
      ∀ w, Supply r (F k (pad k c w.length)) (Outputs f (g w))) :
    Supplies k d := by
  let u := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb size)
  refine ⟨r,hr,fun c => ?_⟩
  obtain ⟨g,hg,h⟩ := gen c
  refine ⟨fun w => Outputs f (g w),h,?_⟩
  rintro T ⟨p,hp,ht⟩
  refine ⟨u (f (.inl ())),_,(hg.seq (hp.map f)).map u,fun w => ?_⟩
  change Relation.ReflTransGen (Step _) _ _ ↔ _
  rw [Program.graph_iff,pad_zero u.injective,Program.Run]
  constructor
  · rintro ⟨x,e,he⟩
    obtain ⟨hz,hs⟩ := (suffix_zero hf (ht w) x).mp he
    exact ⟨_,⟨x,e,hz,rfl⟩,hs⟩
  · rintro ⟨_,⟨x,e,hz,rfl⟩,hs⟩
    exact ⟨x,e,(suffix_zero hf (ht w) x).mpr ⟨hz,hs⟩⟩

end VASS
