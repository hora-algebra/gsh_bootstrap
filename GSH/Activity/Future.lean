module

public import GSH.Activity.Illumination

@[expose] public section

/-! At a real high right opposed to a single U the physical
prediction implies the mathematical pilot, including all
future effective anchors. -/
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
namespace Almanac
variable (F : Almanac T R s C L (Record D M V b Aux))
open Mix.Microscopic
variable {B : GSH.Orbit.Lamp A} (Z : D.E.Coarse B.k)
variable {F Z} {W : Lens} {m : PortRef A M V D b Aux g.d}
    {c₀ x : Nat} {t y q₀ v₀ : Int} {brief : Option Int}
namespace ExposedU
variable (e : ExposedU W m c₀ y q₀ v₀ brief)
    (l : Lit W F B Z) {o : D.E.Mark}
    (wf : m.Known L (Journal.erase w)) (period : q₀=(m.data.val.q.val:Int))
    (nx : Next (Compass.ray B R.letter (Journal.erase w)) c₀ t)
    (addr : Tag (B:=B) (D:=D) Z s.δ c₀ t o)
    (visit : F.Later 10 w m.output j) (seen : t+B.k≤j)
include e l wf period nx addr visit seen

theorem day (ref : F.Represents m c₀ x) :
    Daybreak (B:=B) (D:=D) Z s.δ R.letter o w x j := by
  have m1 := e.positive
  have m2 := e.short
  have m3 := l.window
  have m4 := visit.1
  obtain ⟨qmul,mul⟩ := e.move l ref
  obtain ⟨t',a,b,a'⟩ :
      ∃ t', Next (Compass.ray B R.letter (Journal.erase w)) x t' ∧
        t'+B.k≤j ∧ (t'=t ∨ t'-x=t-c₀) := by
    rcases ref.2.2 with rfl|⟨lo,_,hi⟩
    · exact ⟨t,nx,seen,.inl rfl⟩
    have vertical := local_period wf e.margin period e.positive R.letter
    rcases Compass.change_origin B (by omega : (c₀:Int)≤x)
        (by omega : (x:Int)+q₀+B.k≤m.output) vertical e.positive qmul nx
      with ⟨_,v⟩|⟨a,v,eq,k⟩
    · exact ⟨t,v,seen,.inl rfl⟩
    exact ⟨a,v,by omega,.inr eq⟩
  have lo : c₀≤x := ref.2.2.elim (fun h => Nat.le_of_eq h) And.left
  have v := Compass.same_tag B (Int.dvd_trans l.micro_order mul)
    (Int.dvd_trans l.rough mul) (by omega : (c₀:Int)≤x) a' addr
  have := a.2.1
  refine ⟨t'.toNat,?_⟩
  rw [Int.toNat_of_nonneg (by omega : 0≤t')]
  exact ⟨a,b,v⟩

theorem end_pilot (ok : permitted L w) (future : F.UsesEast h c₀ o.1 w m.output) :
    F.EndOK (B:=B) Z h w m := by
  obtain ⟨x,ref⟩ := e.compressed l.toSufficient
  have eq := m.right_bias
  rw [PortRef.dest,ite_eq_right (by rw [e.angle.2];decide),ref.1] at eq
  refine ⟨ok,?_⟩
  rw [PortRef.east,ite_eq_right (by rw [e.angle.2];decide),e.stored,←eq]
  have dt := e.day l wf period nx addr visit seen ref
  have late : (x:Int)≤j := by
    obtain ⟨_,n,g,_⟩ := dt
    have := n.2.1
    have := B.kp
    omega
  refine ⟨rfl,o,⟨_,visit,x,eq,by omega,dt⟩,fun a t => ?_⟩
  have cyc : (x:Int)%D.E.X.order=(c₀:Int)%D.E.X.order :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      (Int.emod_eq_zero_of_dvd (Int.dvd_trans l.right_order (e.move l ref).2))
  unfold Beacon.View.sees
  rw [Mix.Residues.congr_sub (x:=(a:Int)) rfl cyc]
  exact future a t

end ExposedU
end Almanac
end
end GSH.Mixed.Cold
