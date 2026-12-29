module

public import GSH.PortLamps.Template

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V Aux : Type} {g : RawScale} {R : Raw A g}
    {C : Code A M} {s : GSH.Sites.Scale} {L n b : Nat}
    {p : Param} {U : GSH.Beacon.Tables p} {D : GSH.Beacon.Ports U n}
    {T : Action A M V}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {J : Dispatching F} {E : Ledger F}
    {a c z : PortRef A M V D b Aux g.d}
    {t t' x y v u : Incidence.Program A M V D b Aux g.d}
    {w : Journal A M (Record D M V b Aux) g.d}
    {i j k l m r q : Nat}
    {d : Bid p M V} {o : Ticket p M V}

open Journal Hot

open GSH.Bidding
variable {S S₁ : RegisterState A M V D b Aux g.d}
    {A₀ A₁ : Solicits p} {δ δ' : Int}
    {hist : Replacement p} {m₀ : Mandate p M V}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {W : Lens} {y₀ q₀ r₀ : Int} {brief : Option Int}
    {cut : Nat} {t₀ : Int}


namespace PortFront
open PortLift Dossier PortProbe Bulletin PortPack
variable {v₀ v₁ v₂ : V} {rank : Rank p} {offer : Response p M V} {tag : Bool}
    {log base : Journal A M (Record D M V b Aux) g.d} {qd kd ka : Nat}
    {x₁ : Incidence.Program A M V D b Aux g.d} {post : Option Nat}

open GSH.Fixture GSH.Fixture.EqualEnd Mix.Microscopic
variable {d₀ d₁ : Int} {i' c₀ c₁ : Nat} {lam : D.E.Mark}

namespace LitU

theorem translate (old : LitU F (B:=B) Z A₁ δ k t)
    (words : Words T R t u k l)
    (coord : (l:Int)-δ'=k-δ) :
    LitU F (B:=B) Z A₁ δ' l u := by
  refine ⟨by rw [coord]; exact old.read,?_⟩
  obtain ⟨m,ray,nx,clear,tag,keep⟩ := old.lit
  refine ⟨_,ray,words.next nx,?_,?_,by rw [coord];exact keep⟩
  · intro i p q
    obtain ⟨_,_,_,_,_,_⟩ := F.space.facts
    have shift := words.later (i-l) (by omega)
    rw [show l+(i-l)=i by omega] at shift
    rw [←shift]
    exact clear _ (by omega) (by omega)
  · unfold Almanac.Tag
    rw [show m+((l:Int)-k)-l=m-k by omega]
    exact tag

variable {K : Geom.Control R} {w₁ w₂ : Word A}
    {γ₁ γ₂ : Geom.Run A → Geom.Prior → Record D M V b Aux}

theorem twin (pair : TwinSuffix T K w₁ w₂ k l γ₁ γ₂ t u) :
    Words T R t u (K.coord w₁ k) (K.coord w₂ l) :=
  ⟨pair.labels,fun _ => pair.observed⟩

variable {x' : Incidence.Program A M V D b Aux g.d}
    {f f' : Geom.Frame A M (Record D M V b Aux) g.d}

theorem matchAt (pair : Matched L t u x x' v f f') (size : Wide s g.d L)
    (coord : k+endAt x' f'=l+endAt x f)
    (start : headAt x<k) (finish : headAt x'<l) :
    Words T R t u k l := by
  refine ⟨fun i => ?_,fun i _ => ?_⟩
  · rw [←Tape.base_label T,←Tape.base_label T]
    exact congrArg Prod.fst (pair.bases T _ (by have := size.facts;omega)
      (by omega) (by omega) (by omega))
  · exact pair.signals T R size (by omega) (by omega) (by omega)

end LitU

end PortFront
end
end GSH.Mixed.Cold

