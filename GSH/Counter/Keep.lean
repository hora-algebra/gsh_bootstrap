module

public import GSH.Counter.Short

@[expose] public section

/-!
The top erasure cannot affect a real unequal low input.
This includes one low arm opposite a non-low or short age,
and both mixed-mode orders on a double incidence.
-/
set_option autoImplicit false
namespace GSH.Counter
variable {A D E H : Type} {s : Scale}
    {x y z n m a b u v t r k ξ η : Int}

variable {I : Type} {r₀ : Marks I s.Z}

structure Kept (s : Scale) (n μ ν : Int) : Prop where
  lo : 90≤s.stage n
  hi : s.stage n≤s.Z-11
  cap : s.stage n<200 → μ≤202 ∧ ν≤202

theorem Kept.read (h : Kept s n a b) (B : Table s D E) :
    B.read n=B.decideAt (n%s.period) := by
  simp [Table.read,h.lo,h.hi]

namespace Face
variable {f g : Face} {p d : Bool} {i j : I} {z : Int}

theorem L.closeTwo (h : f.L s) (e : g.R s) (z : Int) :
    -2≤s.theta (f.sum s g z)-f.group s g z ∧ s.theta (f.sum s g z)-f.group s g z≤2 := by
  rw [theta,Int.add_sub_cancel]
  obtain ⟨u,v⟩ := h.smallDrum e
  have := h.comp
  have := h.below
  have := e.comp
  have := e.below
  have := s.jp
  constructor
  · rw [Int.le_ediv_iff_mul_le s.compPos];omega
  · rw [Int.ediv_le_iff_le_mul s.compPos];omega

theorem stage (s : Scale) (f g : Face) (z : Int) :
    s.stage (f.sum s g z)=(s.theta (f.sum s g z)-z*s.Z)%s.Z := by
  unfold Scale.stage
  rw [Int.sub_mul_emod_self_right]

theorem L.keep (h : f.L s) (e : g.R s) (z : Int) (l : -1≤f.top)
    (r : -1≤g.top) (k : 99≤f.top+g.top) (p : f.top+g.top≤s.Z-20) :
    Kept s (f.sum s g z) f.top g.top := by
  obtain ⟨a,b⟩ := h.closeTwo e z
  unfold group at *
  have d := Int.emod_eq_of_lt
    (show 0≤s.theta (f.sum s g z)-z*s.Z by omega)
    (show s.theta (f.sum s g z)-z*s.Z<s.Z by omega)
  rw [←stage] at d
  exact ⟨by omega,by omega,by omega⟩

theorem U.single (h : f.U s r₀ i d) (e : g.R s) (z : Int)
    (l : -1≤g.top) (u : g.top≤1500) :
    Kept s (f.sum s g z) f.top g.top := by
  have := h.top
  have := s.zp
  exact h.toL.keep e z (by omega) l (by omega) (by omega)

theorem V.single (e : g.V s r₀ i d) (h : f.L s) (z : Int)
    (l : -1≤f.top) (u : f.top≤1500) :
    Kept s (f.sum s g z) f.top g.top := by
  have := e.top
  have := s.zp
  exact h.keep e.toR z l (by omega) (by omega) (by omega)

theorem U.dual (h : f.U s r₀ i d) (e : g.V s r₀ j p) (z : Int)
    (different : i≠j) :
    Kept s (f.sum s g z) f.top g.top := by
  have := h.top
  have := e.top
  have := s.zp
  by_cases ok : f.top+g.top≤s.Z-20
  · exact h.toL.keep e.toR z (by omega) (by omega) (by omega) ok
  have m := h.mark
  have n := e.mark
  unfold Marks.left at m
  unfold Marks.right at n
  split at m
  · split at n
    · obtain ⟨a,b,c⟩ := n
      have v : s.Z+220<g.top+f.top := by
        apply Int.lt_of_not_ge
        intro v
        exact c ⟨i,different,by omega,by omega⟩
      obtain ⟨u,w⟩ := h.toL.closeTwo e.toR z
      unfold group at *
      let t := s.theta (f.sum s g z)-z*s.Z
      have rem : s.stage (f.sum s g z)=t-s.Z := by
        rw [stage,show s.theta (f.sum s g z)-z*s.Z=t from rfl]
        have eq : t%s.Z=(t-s.Z)%s.Z := (Int.sub_emod_right t s.Z).symm
        rw [eq,Int.emod_eq_of_lt]
        · unfold t;omega
        · unfold t;omega
      unfold t at rem
      exact ⟨by omega,by omega,by omega⟩
    · omega
  · omega

end Face
end GSH.Counter

