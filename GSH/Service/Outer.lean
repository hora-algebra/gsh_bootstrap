module

public import GSH.Service.Single
public import GSH.Mixed.Geom.WestPeriod

@[expose] public section

/-!
Moving one endpoint in an ordered test. Both retained gaps are
unchanged when the third mark is outside the closed interval.
-/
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

namespace Arc
variable {d : Nat} {v w : Tape A M Y d → Nat → Nat → Prop}

theorem prior (h : Arc v) (k : Arc w) :
    Arc (fun t i j => ∃ n, n≤i ∧ v t n i ∧ w t n j) := by
  apply (h.marks.tail.two k.marks.interior And).left.congr
  intro x y z
  apply propext
  constructor
  · rintro ⟨a,b,rfl,h,k⟩
    refine ⟨headAt a,by rw [head_advance];omega,?_,?_⟩
    · rwa [List.append_assoc (a++b)]
    · rwa [List.append_assoc a b]
  · rintro ⟨n,l,v,w⟩
    obtain ⟨a,b,rfl,rfl⟩ := split_letters x n l
    exact ⟨a,b,rfl,by rwa [←List.append_assoc (a++b)],by rwa [←List.append_assoc a b]⟩

theorem further (h : Arc v) (k : Arc w) :
    Arc (fun t i j => ∃ n, j≤n ∧ n≤headAt t ∧ v t i n ∧ w t j n) := by
  apply (h.marks.interior.two k.marks.head And).right.congr
  intro x y z
  apply propext
  constructor
  · rintro ⟨a,b,rfl,h,k⟩
    refine ⟨headAt (x++y++a),by rw [head_advance (x++y)];omega,
      by rw [head_advance,head_advance (x++y),head_advance a];omega,?_,?_⟩
    · rwa [←List.append_assoc (x++y),List.append_assoc x y]
    · rwa [←List.append_assoc]
  · rintro ⟨n,l,r,v,w⟩
    rw [head_advance] at r
    obtain ⟨a,b,rfl,e⟩ := split_letters z (n-headAt (x++y)) (by omega)
    have eq : n=headAt (x++y++a) := by rw [head_advance];omega
    subst n
    refine ⟨a,b,rfl,?_,?_⟩
    · rw [←List.append_assoc x y,List.append_assoc (x++y)];exact v
    · rw [List.append_assoc (x++y)];exact w

end Arc
end
end GSH.Mixed.Cold
