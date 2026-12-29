module

public import GSH.Strip.Band

@[expose] public section

/-! The marked priority needs no comparison of the two
angular names and no knowledge of the continuation product. -/
set_option autoImplicit false
namespace GSH.Strip
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
open Dispatch Mix.Residues
variable {step m w α β u₁ u₂ : Int} {a a' c c' : S.tag}
open Mix.Tiles Survey
variable {h : H} {f : High.Line A} {z₀ u₀ s₀ : Int}
variable {X : Type} {b len cap : Nat} {J : Survey.Reading F X}
    {v : Input A M X s g}
variable {y₀ : Seed s g}
variable {give : Point s g len → H}

structure Contact (F : Almanac T R s C L Y) (t : Tape A M Y g.d)
    (i r : Nat) (S : Dispatch.Station K P) (a c : S.tag) (step w : Int) : Prop where
  size : Sized S step w
  period : F.P.N*F.P.D=S.F.N
  test : ∃ u x y j z e : Int,
    r≤u ∧ u≤r+w ∧
    S.B.west a x ∧ u=i+x+j*step ∧ S.F.R c y ∧ 0≤e ∧ e≤1 ∧
    (r:Int)+F.P.N*F.P.D<z+F.P.B ∧ z+F.P.N*F.P.D<r+F.P.B ∧
    y=top (F.P.N*F.P.D) (F.grid t) z-1-u+P.D*e

theorem recover (wide : len≤n) (large : step≤2*(cap:Int)) (early : b≤s.R)
    (d : Present F t i len b r step) (div : step∣m)
    (test : Contact F t i r S a c step w) (give : Point s g len → H) :
    ∃ v, priority S len b step w give (J.input n cap m t i)=
      some (cross (S.read a) (S.read c) (some (give v))) ∧
      path (T:=T) (R:=R) t i (route v)=r := by
  obtain ⟨v,α,h,e,k⟩ := present (J:=J) wide large early d div
  obtain ⟨u,x,y,j,z,l,lo,hi,a,place,c,p,q,v₀,v₁,b⟩ := test.test
  refine ⟨v,?_,k⟩
  rw [priority,h,Option.bind_some]
  exact decode_eq test.size (west a lo hi place e) (east c p q test.period lo hi ⟨v₀,v₁⟩ b) _

theorem service {o : Station.Calls p M V H K.n}
    (wide : len≤n) (large : step≤2*(cap:Int)) (early : b≤s.R)
    (d : Present F t i len b r step) (div : step∣m)
    (test : Contact F t i r S a c step w)
    (read : o.mark=priority S len b step w give (J.input n cap m t i))
    (f : High.Line A) (z l : Int) (u : M) :
    ∃ v, Station.payment (T:=T) (pair (first (S.read a)) (last (S.read c)))
      (some (give v)) u (S.issued o f z l u) ∧
      path (T:=T) (R:=R) t i (route v)=r := by
  obtain ⟨v,e,k⟩ := recover (J:=J) wide large early d div test give
  exact ⟨_,S.mark o (read.trans e) _,k⟩

end
end GSH.Strip
