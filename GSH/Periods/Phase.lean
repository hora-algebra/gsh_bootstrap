module

public import GSH.Periods.Broken

@[expose] public section

/-! Recover the entire old phase from the last q letters
before the break, even when the new letter bears a mark. -/
set_option autoImplicit false
namespace GSH.Periods
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
variable {b a : Nat}
open Survey Mix.Period
variable {X : Type} {f f' : High.Line A} {j' b' q' r' len cap : Nat} {m : Int}

def unfoldAt (q : Nat) (g : Int → Decorated A M) (x : Int) :=
  (g (x%q-q)).1

theorem cycle (q : Nat) (g : Int → Decorated A M) : Periodic q (unfoldAt q g) := by
  intro x; simp only [unfoldAt,Int.add_emod_right]

def phase (T : Action A M V) (R : Raw A g) (t : Tape A M Y g.d)
    (r q n : Nat) :=
  unfoldAt q (rawWindow (T:=T) (R:=R) n t r)

theorem phase_end (fit : q≤n) (lo : i+q≥r) (hi : i<r) :
    phase T R t r q n (i-r:Int) = (Tape.observed T R t i).1 := by
  have p : (i-r:Int)%q=(i-r:Int)+q := by
    rw [←Int.add_emod_right _ (q:Int),Int.emod_eq_of_lt (by omega) (by omega)]
  unfold phase unfoldAt rawWindow restrict
  rw [p,Int.add_sub_cancel,ite_eq_left (by omega)]
  simp only [show r+(i-r:Int)=(i:Int) by omega,Int.toNat_natCast]

theorem phase_eq (dep : Departure T R t i b q r) (pos : 0<q) (fit : q≤n)
    {j : Nat} (lo : i+b≤j) (hi : j<r) : phase T R t r q n (j-r:Int) = (Tape.observed T R t j).1 := by
  by_cases e : j+q≥r
  · exact phase_end fit e hi
  have h : j+q<r := by omega
  have l := phase_eq dep pos fit (j:=j+q) (by omega) h
  rw [dep.period _ lo h,Int.natCast_add,
    show (j:Int)+q-r=(j-r:Int)+q by omega] at l
  unfold phase at l
  rw [cycle] at l
  exact l
termination_by r-j
decreasing_by omega

end
end GSH.Periods
