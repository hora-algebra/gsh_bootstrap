module

public import GSH.Relocation.Cost
public import GSH.Settling.Authorize
public import GSH.Mixed.Geom.SmoothPrompt
public import GSH.Mixed.PacketPrefix

@[expose] public section

set_option autoImplicit false
namespace GSH.Relocation
open GSH.Avoider GSH.Recall GSH.Mixed GSH.Mixed.Geom Geom.Tape GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {A M V Y : Type} {L : Nat} {g : RawScale} {T : Action A M V}
    {R : Raw A g} {s : GSH.Sites.Scale} {C : Code A M}
    {t u v w l r l' r' : Geom.Tape A M Y g.d} {a b i j k n m p₀ q z : Nat}
    {F : Almanac T R s C L Y} {f : Frame A M Y g.d}
    {i' j' k' q' n' m' fore aft : Nat}

open Dispatch PacketSpec Settling Assimilation Rejoin
variable {p : Param} {H E : Type}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {G : Board K H Y g.d}
    {ψ : In p V} {φ : Out p M V} {msg : HName p} {post post' : Option Nat}
    {x x' : Nat}

theorem shortened (ok : Authorized F S G t i x q ψ φ post msg)
    (laws : Laws T) (smooth : F.SmoothPrompt S G)
    (new : WellFormed L v)
    (past : SamePast t v j) (eq : (F.line t).Exposed (F.line v) j)
    (site : (F.line t).site j) (endAt : q≤j) (next : x≤j) :
    Authorized F S G v i x q ψ φ post msg ∧ F.anchor S G t i=F.anchor S G v i := by
  have nxt : (F.line t).next i≤j := by rw [ok.next];exact next
  have common : F.SmoothCommon S t v i :=
    ⟨ok.valid,new,(past.shorter nxt).smooth _,Nat.lt_of_le_of_lt nxt eq.other⟩
  have steady := common.same_steady smooth
  refine ⟨⟨common.ok',common.next.symm.trans ok.next,by rw [←steady];exact ok.desk,
    (HName.exposed eq site endAt next).mp ok.route,ok.goal,?_,?_⟩,common.same_anchor smooth⟩
  · obtain ⟨k,r,v'⟩ := ok.rank
    obtain ⟨good,seen,slot⟩ := rank_valid.mp r
    have first := (common.seen smooth).eq good.2
    refine ⟨k,rank_valid.mpr ⟨(common.ok_iff smooth).mp good,?_,?_⟩,v'⟩
    · rw [←first]
      exact (eq.visible site next).mp seen
    rw [←first,←eq.slot site (Nat.le_trans seen.after next) next]
    exact slot
  intro z
  have e : total F t i=total F v i := common.rate laws
  rw [←steady,←e]
  exact ok.pays _

end
end GSH.Relocation
