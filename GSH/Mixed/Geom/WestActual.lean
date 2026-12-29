module

public import GSH.Mixed.Geom.WestPeriod
public import GSH.Mixed.Geom.ReceivingRamp

@[expose] public section

/-! Recovery of a physical short-source claim, including a
positive displacement on a different preceding template. Only
the vacancy condition is checked on the actual structural line.
It is a consequence of the clean interval from the origin. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom.West
open GSH.Avoider GSH.Dispatch GSH.Pilot GSH.Mix GSH.Mix.Residues
open scoped Classical
noncomputable section

variable {α M V E I : Type} {T : Action α M V}
    {p : PacketSpec.Param} {K : Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {num step u e w z : Int} {reg : Registry I num S.F.N}
    {s : GSH.Sites.Scale} {A : GSH.Recall.Line}
    {d d' c i j : Nat} {l m : S.tag}
variable {g : RawScale} {R : Raw α g} {C : Code α M} {L : Nat} {D : Type}
    {B : Timeline T R s C L D} {H : Control R} {w' : Word α} {Q : Group α}
    {W : Panel H w' T B.text} {y : Run α → Prior → D} {a n k : Nat}
    {P' : Pins H} {F : Run α}

theorem Names.direct (ready : Ready S s step) (metric : A.Measured s.δ s.g)
    (old : A.site j) (live : j<A.bound)
    (arm : S.B.west l u) (located : (c:Int)=j+u) : Names S reg step s A c j l := by
  have := ready.length arm
  have := metric.order
  exact ⟨old,live,by omega,⟨u,0,arm,Int.le_refl _,by rw [Int.zero_mul];omega,
    fun bad => (bad rfl).elim⟩,fun _ late early _ _ => by omega⟩

theorem Names.positive (old : B.line.site j) (live : j<B.stop)
    (arm : S.B.west l u) (expo : 0<e) (located : (c:Int)=j+u+e*step)
    (lift : ∃ h, Guards.Lift reg.book reg.m e h u)
    (order : j≤c) (tiny : k≤s.R)
    (clean : GSH.Sites.Low s B.observed (j+200*s.R) (c-k)) :
    Names S reg step s B.line c j l := by
  refine ⟨old,live,order,⟨u,e,arm,Int.le_of_lt expo,by omega,fun _ => lift⟩,?_⟩
  intro i late early valid
  have := B.space.facts
  have := B.space.large
  exact B.vacant clean (by omega) (by omega) valid

variable (recv : Group.Receiver H w' Q)
    (link : Group.ToLow H w' a Q) (right : W.Actual y) (run : W.run=Q.run)
    (site : B.line.site j) (live : j<B.stop)
    (origin : (j:Int)+a=W.fromRight Q.x+i) (location : W.fromRight Q.x=(c:Int))
    (arm : S.B.west l u)

include site live origin location arm in
theorem unshifted (ready : Ready S s step) (cut : (a:Int)=i+u) :
    Names S reg step s B.line c j l :=
  Names.direct ready B.metric site live arm (by omega)

include recv link right run site live origin location arm in
theorem shifted (motion : Shifted P' w' a F) (guard : CoverLeft R w' n a)
    (before : n≤i) (onset : F.lo≤i+100*s.R) (tiny : seamMargin H≤s.R)
    (expo : 0<e) (cut : (a:Int)=i+u+e*step) (order : i≤a)
    (lift : ∃ h, Guards.Lift reg.book reg.m e h u) :
    Names S reg step s B.line c j l := by
  have := B.space.facts
  exact Names.positive (B:=B) site live arm expo (by omega) lift (by omega) tiny
    ((recv.left_view (i:=j+200*s.R) link motion guard right run location
      (by omega) (by omega)).low B.space.align)

end
end GSH.Mixed.Geom.West
