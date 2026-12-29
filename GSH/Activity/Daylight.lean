module

public import GSH.Activity.Genuine

@[expose] public section

/-! An ordinary key in the interior of the protected right
makes a genuine microscopic marker available in time. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider Dispatch PacketSpec
open scoped Classical
noncomputable section
variable {A M V H Y E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g}
    {C : Code A M} {L : Nat}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
open Incidence
variable {U : Beacon.Tables p} {n b : Nat} {D : Beacon.Ports U n} {Aux : Type}
open GSH.Recall
variable {d : Nat} {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z : Nat}
    {a c : PortRef A M V D b Aux g.d}
open Mix.Period Mix.Microscopic

namespace Compass
variable (B : GSH.Orbit.Lamp A) {f : High.Line A} {v t : Int}

theorem by_key (small : B.Q≤s.g)
    (key : GSH.Sites.Key s (fun i => f i) j)
    (margin : v+3*s.g≤j) (nx : Next (B.right f) v t) :
    t+B.k≤(j:Int)+23*s.g := by
  have k := B.look
  have b := B.bound
  have p := B.spacing
  have l := B.bp
  have nq := Int.mul_nonneg (Int.natCast_nonneg B.n) (Int.le_of_lt p)
  apply Int.le_of_not_gt
  intro bad
  have low := B.marks.no_past (f:=f) (l:=(j:Int)+20*B.B) (u:=(j:Int)+20*s.g)
    p (by omega) (fun i a c hit => by
      have ok : B.right f (i-B.k) := by
        unfold GSH.Orbit.Lamp.right GSH.Orbit.Lamp.left
        rw [Int.sub_add_cancel];exact hit
      have := nx.2.2 _ ok (by omega)
      omega)
  obtain ⟨q,z,pos,short,per,agree⟩ := low
  apply key
  refine ⟨q.toNat,by omega,by omega,?_⟩
  intro i lo hi
  dsimp
  rw [Int.toNat_of_nonneg (by omega : 0≤q)]
  rw [agree (i+q:Int) (by omega) (by omega),agree i (by omega) (by omega),per]

theorem literal_key (T : Action A M V) (R : Raw A g)
    {t : Tape A M Y g.d} (key : GSH.Sites.Key s (Tape.observed T R t) j)
    (clean : Unmarked (Tape.observed T R t) j (j+20*s.g)) :
    GSH.Sites.Key s (fun i => High.line R.letter (letters t) i) j := by
  rintro ⟨q,pos,short,per⟩
  apply key
  refine ⟨q,pos,short,?_⟩
  intro i lo hi
  apply Prod.ext
  · rw [Tape.observed,Tape.observed,Tape.signal_label,Tape.signal_label]
    exact per i lo hi
  rw [clean (i+q) (by omega) hi,clean i lo (by omega)]

theorem by_site (W : Timeline T R s C L Y)
    (small : B.Q≤s.g) (positive : 0≤v) (later : v+2*s.δ≤i)
    (ok : Alive W.line i) (nx : Next (ray B R.letter W.text) v t)
    (bare : Unmarked W.observed (v.toNat+20*s.R) i) :
    t+B.k≤i := by
  have := W.space.room
  have := s.enough
  obtain ⟨j,key,lo,hi,_⟩ := W.key ok.2 ok.1
  have clear : Unmarked W.observed j (j+20*s.g) := bare.inside (by omega) (by omega)
  have := B.kp
  have := by_key B small (literal_key T R key clear) (f:=High.line R.letter (letters W.text))
    (by omega) nx
  omega

end Compass
end
end GSH.Mixed.Cold
