module

public import GSH.Survey.FixedGrid

@[expose] public section

/-! Bare right distance to the last letter of the unextended
period. It also determines the angular distance used on the
left. Points up to the actual end, and negative points, use
the true two-sided grid. -/
set_option autoImplicit false
namespace GSH.Survey
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
open Mix.Tiles Mix.Residues
variable (F : Almanac T R s C L Y)

def bare (t : Tape A M Y g.d) (x : Int) :=
  if x≤headAt t then top (F.P.N*F.P.D) (F.grid t) x-1-x else 0

def corrected (D x : Int) := x+(if x = -1 then 1 else 0)*D

def selector (t : Tape A M Y g.d) (x : Int) := corrected F.P.D (bare F t x)

theorem actual (t : Tape A M Y g.d) (h : x≤headAt t) :
    selector F t x=Mix.Tiles.distance F.P.D (F.P.N*F.P.D) (F.grid t) x := by
  simp only [selector,corrected,bare,ite_eq_left h,Mix.Tiles.distance,mode]
  split <;> split <;> omega

theorem natural (t : Tape A M Y g.d) (h : i≤headAt t) :
    selector F t i=F.zeta t i := by
  have x : ((F.chart t).scalar i:Int)=anchor F.P.D (F.P.N*F.P.D) (F.grid t) i :=
    F.P.exact _ _ _
  rw [actual F _ (Int.ofNat_le.mpr h)]
  unfold Almanac.zeta
  have r : i≤(F.chart t).scalar i := (F.P.range _ _ i).1
  unfold anchor at x
  omega

theorem negative (x : Int) (nx : x≤0) : Observable (fun t => bare F t x) := by
  have a : Observable (fun t => F.grid t x) :=
    angle F.P (Sweep.marks T R s C F.ha F.hm) F.residue x nx
      (fun t _ _ a b => Sweep.spacing T R s C F.ha F.hm t a b)
  apply a.by_equal
  intro t u e
  simp only [bare,ite_eq_left (show x≤headAt t by omega),ite_eq_left (show x≤headAt u by omega),top,e]

theorem clipped (k : Nat) :
    Marked (fun _ : Tape A M Y d => fun i => min k i) :=
  Bilateral.left (Observable.gap_cap _)

theorem marked (x : Int) : Marked (fun t i => bare F t (i+x)) := by
  let z := (-x).toNat
  let m (t : Tape A M Y g.d) (i : Fin (z+1)) := bare F t ((i.val:Int)-z)
  have pre : Observable m := Observable.families (Listed.fin (z+1))
    (fun l => negative F _ (by omega))
  apply ((F.seam_marked.relative_marked x).two
    ((clipped z).two (Marked.word pre) Prod.mk) Prod.mk).by_equal
  intro t i u j hi hj e
  obtain ⟨p,h⟩ := Prod.mk.inj e
  obtain ⟨k,l⟩ := Prod.mk.inj h
  by_cases b : (i:Int)+x<0
  · have k' : i=j := by unfold z at k;omega
    subst j
    have g := congrFun l ⟨i,by unfold z;omega⟩
    unfold m at g
    simpa only [show (i:Int)-z=i+x by unfold z;omega] using g
  have c : 0≤(j:Int)+x := by unfold z at k;omega
  unfold Marked.relative at p
  unfold bare
  by_cases a : (i:Int)+x≤headAt t
  · rw [ite_eq_left (by omega)] at p
    split at p
    next w =>
      rw [ite_eq_left a,ite_eq_left w.2]
      have := Option.some.inj p
      unfold Almanac.seam at this
      rwa [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg c] at this
    contradiction
  rw [ite_eq_right (by omega)] at p
  split at p
  · contradiction
  next w => rw [ite_eq_right a,ite_eq_right (by omega)]

end
end GSH.Survey
