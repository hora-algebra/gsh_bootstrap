module

public import GSH.Intervals.Key

@[expose] public section

/-! Single-valued output at the estimated endpoints. -/
set_option autoImplicit false
namespace GSH.Intervals
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Avoider Recall
open scoped Classical
noncomputable section
variable {A M Y : Type} {d i j u v z n : Nat}
    {a b c t t' l r : Tape A M Y d}
variable {L : Nat} {B B' : Basis A M Y d} {f f' : Frame A M Y d}
variable {area b₀ q : Nat}
variable {k k' : Key A M Y d area b₀}

theorem Key.same (u : k.fits L q t i j) (v : k'.fits L q t i j) : k.output=k'.output := by
  obtain ⟨lo,_,a,b,e,h,p⟩ := u
  obtain ⟨_,_,a',b',e',h',p'⟩ := v
  have := k.bounds
  have := k'.bounds
  obtain ⟨rfl,rfl,_,g,l,r⟩ := p.same p' (by omega) (by omega)
  simp only [Key.output,r,g,l,show k.x=k'.x by omega,show k.y=k'.y by omega]

theorem Key.transfer {w : A} (u : k.fits L q t i j) (h : Smooth w t t' z)
    (early : j+24*d<z) : k.fits L q t' i j := by
  obtain ⟨lo,tag,a,b,e,f,p⟩ := u
  exact ⟨lo,tag,a,b,e,f,p.stable h (by have := k.bounds;omega)⟩

structure Source (L area b₀ q : Nat) (t : Tape A M Y d) (i j : Nat) (u v : Nat)
    (B : Basis A M Y d) : Prop where
  piece : Piece L t u v B
  period : B.val.q.val=q
  start : i≤u+area
  active : u≤i+b₀+10*d
  late : j≤v+10*d
  close : v≤j+20*d
  length : i+b₀+20*d<j

theorem witness (a : Source L area b₀ q t i j u v B) :
    ∃ k : Key A M Y d area b₀, k.fits L q t i j ∧
      k.output=(B.val.payload,(u:Int)-B.val.startTrim.val-i+j-(v+B.val.endTrim.val:Nat)) := by
  obtain ⟨piece,q,h,l,r,e,len⟩ := a
  let k : Key A M Y d area b₀ := ⟨B,⟨u+area-i,by omega⟩,⟨v+10*d-j,by omega⟩⟩
  have x : (u:Int)=i+k.x := by simp only [k,Key.x];omega
  have y : (v:Int)=j+k.y := by simp only [k,Key.y];omega
  refine ⟨k,⟨len,q,u,v,x,y,piece⟩,Prod.ext rfl ?_⟩
  change k.x-B.val.startTrim.val-k.y-B.val.endTrim.val=_
  omega

end
end GSH.Intervals
