import Proofs.Upper.WholeDeletion.Observe

namespace VASS.Ordinary.Travel.Pricing.Shorten.Packing

variable {d k l L B C H M : ℕ} {I J K : Type} [DecidableEq K]
  {Q : K → Query d J} {A : K → I → Arc d → ℤ}
  {e y : K → Holding d} {w : List (Arc d)}

variable {u v : List (Var d K J)} {s : K × J} {a c : K}
  {n f p : Inventory d K (Var d K J)}

def path : Holding d → List (Arc d)
  | .walk u _ => u
  | .pile _ => []

def pieces : Holding d → List (List (Arc d))
  | .walk _ _ => []
  | .pile bs => bs

def installed (Q : K → Query d J) (A : K → I → Arc d → ℤ) (e : K → Holding d) (a : K) :
    Slot d (I ⊕ K × J) :=
  {slot Q A a with guard := if (e a).active = 0 then ∅ else (Q a).guard}

theorem installed_bounded (hq : ∀ a, (Q a).Ready L) (ha : ∀ a, Limited (Q a).graph (A a) L)
    (hk : ∀ a, (Q a).guard.card ≤ k) (e : K → Holding d) (a : K) :
    (installed Q A e a).Bounded k ((B+1)*L) := by
  refine {bounded hq ha hk a with counters := ?_}
  simp only [installed]
  split
  · simp
  · exact hk _

theorem installed_valid (h : (e a).sound (Q a) B) (A : K → I → Arc d → ℤ) :
    (installed Q A e a).valid (path (e a)) (e a).peak := by
  unfold installed
  cases he : e a with
  | walk =>
    rw [he] at h
    simp only [Holding.active,one_ne_zero,if_false]
    exact ⟨h.1.1,h.2⟩
  | pile =>
    simp only [Holding.active,if_true]
    exact ⟨Return.empty _ _ (by simp),fun _ _ _ _ hi => (Finset.notMem_empty _ hi).elim⟩

theorem installed_high (h : (e a).high (Q a) H) (A : K → I → Arc d → ℤ) :
    (installed Q A e a).high (path (e a)) H := by
  unfold installed
  cases he : e a with
  | walk =>
    rw [he] at h
    simp only [Holding.active,one_ne_zero,if_false]
    exact h
  | pile => exact fun hn => (hn rfl).elim

variable [DecidableEq J]

structure Encodes (Q : K → Query d J) (e : K → Holding d)
    (n : Inventory d K (Var d K J)) : Prop where
  path_eq : ∀ a, n.word a = path (e a)
  pieces_eq : ∀ a, groups a n.extra = pieces (e a)
  sign : ∀ a j, reading ((Q a).test j) (words e a) = slack (a,j) n.extra

theorem encode_all [Fintype K] [Fintype J] (h : ∀ a, (e a).sound (Q a) B) :
    ∃ n, Encodes Q e n := by
  obtain ⟨u,hg,hr⟩ := encode (fun a => pieces (e a))
    (fun s : K × J => (reading ((Q s.1).test s.2) (words e s.1)).toNat)
  refine ⟨⟨fun a => path (e a),u⟩,fun _ => rfl,hg,fun a j => ?_⟩
  rw [hr]
  exact (Int.toNat_of_nonneg ((h a).tests j)).symm

theorem Encodes.exact (h : Encodes Q e n) : unpack n = words e := by
  funext a
  rw [unpack,h.path_eq,h.pieces_eq,words]
  cases e a <;> simp [path,pieces,Holding.inventory]

theorem Encodes.blocks (h : Encodes Q e n) (hs : ∀ a, (e a).sound (Q a) B)
    (a : K) (w : List (Arc d)) (hw : .inl (a,w) ∈ n.extra) :
    WeakBlock (Q a).graph (Q a).guard (Q a).test B w := by
  have hm := mem_groups.mpr hw
  have hv := hs a
  rw [h.pieces_eq] at hm
  cases he : e a <;> rw [he] at hm hv
  · exact (List.not_mem_nil hm).elim
  · exact hv _ hm

end VASS.Ordinary.Travel.Pricing.Shorten.Packing
