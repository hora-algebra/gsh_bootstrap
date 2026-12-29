module

public import GSH.Mixed.Geom.SmoothShift

@[expose] public section

/-! Transitivity permits changing the horizon independently
on the two tapes, e.g. at their next hard stops. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom.Tape
open GSH.Avoider GSH.High
open scoped Classical
noncomputable section

variable {α M V D : Type} {L d : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {t u v w : Tape α M D g.d}
  {x b c z i j h : Nat} {a : α}

open GSH.Mixed.Cold
variable {l p t₀ u₀ v₀ w₀ : Tape α M D d}

theorem Calm.exchange (q : Calm d h x (l++t₀)) (p : Calm d (h+headAt l) x u₀) :
    Calm d h x (l++u₀) := by
  have := p.length
  constructor
  · rw [head_advance]
    omega
  · intro i lo touch
    rcases (touches_append _ _ _).mp touch with yes|⟨j,e,yes⟩
    · exact q.clear i lo (yes.left _)
    exact p.clear j (by omega) yes
  intro b k j y r fin
  rcases fin.split with ⟨w,f,_⟩|f
  · exact q.exits (f.append t₀)
  obtain ⟨_,act⟩ := p.exits f
  unfold width headAt at *
  exact ⟨by omega,fun live => by have := act live;omega⟩

theorem Smooth.trans (left : Smooth a t₀ u₀ x) (right : Smooth a u₀ v₀ x) :
    Smooth a t₀ v₀ x := by
  have same (i : Nat) (hi : i<x) : line a (letters t₀) i=line a (letters v₀) i :=
    (left.literal hi).trans (right.literal hi)
  obtain ⟨l,t,u,rfl,e,p,q,_⟩ := left
  obtain ⟨m,w,v,f,rfl,r,s,_⟩ := right
  rcases List.append_eq_append_iff.mp (e.symm.trans f) with ⟨z,rfl,rfl⟩|⟨z,rfl,rfl⟩
  · rw [head_advance] at s
    exact ⟨l,t,z++v,rfl,List.append_assoc ..,p,q.exchange s,fun i _ hi => same i hi⟩
  rw [head_advance] at p
  exact ⟨m,z++t,v,List.append_assoc ..,rfl,r.exchange p,s,fun i _ hi => same i hi⟩

theorem Smooth.reflexive (a : α) (live : x≤headAt t₀) : Smooth a t₀ t₀ x :=
  SamePast.smooth ⟨t₀,[],[],(List.append_nil _).symm,(List.append_nil _).symm,live⟩ a

theorem Smooth.head (h : Smooth a t₀ u₀ x) (e : t₀=l++p) (live : x≤headAt l) :
    Smooth a l u₀ x :=
  (SamePast.smooth ⟨l,[],p,(List.append_nil _).symm,e,live⟩ a).trans h

theorem Smooth.head₂ (h : Smooth a t₀ u₀ x) (e : u₀=l++p) (live : x≤headAt l) :
    Smooth a t₀ l x :=
  (h.symm.head e live).symm

end
end GSH.Mixed.Geom.Tape
