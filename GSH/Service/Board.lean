module

public import GSH.Incidence.Redirect
public import GSH.Mixed.Almanac

@[expose] public section

/-! Finite branches supplied by the local exceptions.
A directed point may be arbitrarily far from its branch label. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider Dispatch PacketSpec
open scoped Classical
noncomputable section
variable {A M V H Y E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g}
    {C : Code A M} {L : Nat}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
variable (F : Almanac T R s C L Y) (S : Station K P)

structure Board {A M V : Type} {T : Action A M V} {p : Param}
    (K : Dispatch.Service T p) (H Y : Type) (d : Nat) where
  calls : Tape A M Y d → Nat → Station.Calls p M V H K.n
  finite : Marked calls
  path : Tape A M Y d → Nat → H → Nat
  forward : ∀ t i h, i≤path t i h
  bound : Arc (fun t i j h => path t i h≤j)

namespace Almanac
variable (B : Board K H Y g.d)
    {t t' : Tape A M Y g.d} {i j a : Nat}

theorem inside (h : Tape.WellFormed L t) (k : j<(F.line t).bound) : j≤headAt t :=
  Nat.le_of_lt_succ (Nat.lt_of_lt_of_le k (F.within _ h))

def zeta (t : Tape A M Y g.d) (i : Nat) := ((F.chart t).scalar i-i : Nat)

theorem zeta_marked : Marked F.zeta := F.scalar

theorem scalar_le : Arc (fun t i j => (F.chart t).scalar i≤j) := by
  apply (F.scalar.left.two (Arc.cap s.g) (· ≤ ·)).iff
  intro t i j _ _
  have x : i≤(F.chart t).scalar i ∧ (F.chart t).scalar i<i+s.g :=
    F.P.range _ _ i
  omega

def available (t : Tape A M Y g.d) (i j : Nat) :=
  Tape.WellFormed L t ∧ Alive (F.line t) i ∧ i+S.widthAt≤j ∧
    j<(F.line t).bound ∧ (F.line t).next i=j

theorem arc_available : Arc (F.available S) := by
  apply ((F.cold.live.current.left.two (Arc.limit S.widthAt) And).two F.cold.successor And).iff
  intro t i j _ _
  constructor
  · rintro ⟨⟨⟨wf,a⟩,b⟩,_,c,d⟩; exact ⟨wf,a,b,c,d⟩
  · rintro ⟨wf,a,b,c,d⟩; exact ⟨⟨⟨wf,a⟩,b⟩,wf,c,d⟩

def highOK (t : Tape A M Y g.d) (i : Nat) :=
  F.available S t i ((F.line t).next i)

def compute (t : Tape A M Y g.d) (i j : Nat) :=
  S.inspect R.letter t i j (B.calls t i) (F.zeta t i)

theorem arc_compute : Arc (F.compute S B) :=
  S.inspectAt R.letter F.ha F.hm B.finite.left (F.scalar.left.map Nat.cast)

def highData (t : Tape A M Y g.d) (i : Nat) : Option (Steady p M V H) :=
  if F.highOK S t i then some (F.compute S B t i ((F.line t).next i)) else none

theorem high_marked : Marked (F.highData S B) := by
  apply Marked.dynamic (F.arc_available S) (F.arc_compute S B)
  intro t i y _
  rw [highData]
  constructor
  · split
    next h =>
      intro e
      exact ⟨_,Nat.le_of_lt ((F.line t).next_adv i),F.inside h.1 h.2.2.2.1,h,Option.some.inj e⟩
    simp
  · rintro ⟨j,_,_,a,b⟩
    obtain rfl := a.2.2.2.2
    rw [ite_eq_left (show F.highOK S t i from a),b]

include B in
theorem valid_high : Marked (F.highOK S) := by
  apply (F.high_marked S B).by_equal
  intro t i u k _ _ eq
  rw [highData,highData] at eq
  split at eq <;> split at eq <;> simp_all only [reduceCtorEq]

end Almanac
end
end GSH.Mixed.Cold
