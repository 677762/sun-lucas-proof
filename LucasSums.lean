/-
  Two Lucas-sequence divisibility problems, OEIS A247937 and A247940.
  A is an integer. We exclude A = 0 in the positive theorems.
  The family definitions below also allow the index 0.
  Only Lean's bundled Init library is used.
-/
import Init
#eval Lean.versionString
set_option maxHeartbeats 4500000
set_option maxRecDepth 4500
set_option linter.unusedVariables false
namespace LucasSums

/-- M = [A,1;1,0]. Its n-th power is U_n M + B_n I. -/
def pair (a : Int) : Nat → Int × Int
  | 0 => (0,1)
  | n+1 => let p := pair a n; (a*p.1 + p.2, p.1)

def U (a : Int) (n : Nat) := (pair a n).1
def B (a : Int) (n : Nat) := (pair a n).2
def V (a : Int) (n : Nat) := a * U a n + 2 * B a n

theorem u0 (a : Int) : U a 0 = 0 := rfl
theorem b0 (a : Int) : B a 0 = 1 := rfl
theorem us (a : Int) (n : Nat) : U a (n+1) = a * U a n + B a n := rfl
theorem bs (a : Int) (n : Nat) : B a (n+1) = U a n := rfl
theorem u1 (a : Int) : U a 1 = 1 := by rw [us,u0,b0]; grind only
theorem v0 (a : Int) : V a 0 = 2 := by rw [V,u0,b0]; grind only
theorem v1 (a : Int) : V a 1 = a := by rw [V,u1,bs,u0]; grind only
theorem u_rec (a : Int) (n : Nat) :
    U a (n+2) = a * U a (n+1) + U a n := by rw [us a (n+1), bs]
theorem v_rec (a : Int) (n : Nat) :
    V a (n+2) = a * V a (n+1) + V a n := by
  simp only [V,us,bs]
  grind only

theorem product (a : Int) (m n : Nat) :
    U a (m+n) = a * U a m * U a n + U a m * B a n + B a m * U a n ∧
    B a (m+n) = U a m * U a n + B a m * B a n := by
  induction n with
  | zero => simp only [Nat.add_zero, u0, b0]; constructor <;> grind only
  | succ n ih =>
    rw [← Nat.add_assoc, us a (m+n), bs a (m+n), ih.1, ih.2, us, bs]
    constructor <;> grind only

def sign (n : Nat) : Int := if n%2 = 0 then 1 else -1

theorem cassini (a : Int) (n : Nat) :
    (a*U a n+B a n)*B a n-U a n*U a n = sign n := by
  induction n with
  | zero => rw [u0,b0]; change _ = (1:Int); grind only
  | succ n ih =>
    have hs : sign (n+1) = -sign n := by unfold sign; split <;> split <;> omega
    rw [hs, ← ih, us, bs]
    grind only

/-- C a r d x y means M^r is x M + y I modulo d. -/
def C (a : Int) (r d : Nat) (x y : Int) : Prop :=
  (d:Int) ∣ U a r - x ∧ (d:Int) ∣ B a r - y

def Hit (a : Int) (r d : Nat) (s : Int) := C a r d 0 s

variable {a : Int} {r d e n m : Nat} {x y s : Int}

theorem exactC (a : Int) (r d : Nat) : C a r d (U a r) (B a r) :=
  ⟨⟨0, by grind only⟩, ⟨0, by grind only⟩⟩

theorem C.mul {t : Nat} {z w : Int} (h : C a r d x y) (g : C a t d z w) :
    C a (r+t) d (a*x*z+x*w+y*z) (x*z+y*w) := by
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := h
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := g
  let l := U a t
  let k := B a t
  constructor
  · refine ⟨a*p*l+a*x*u+p*k+x*v+q*l+y*u, ?_⟩
    rw [(product a r t).1]
    unfold l k
    grind only
  · refine ⟨p*l+x*u+q*k+y*v, ?_⟩
    rw [(product a r t).2]
    unfold l k
    grind only

theorem C.adjust {z w : Int} (h : C a r d x y)
    (hx : (d:Int) ∣ x-z) (hy : (d:Int) ∣ y-w) : C a r d z w := by
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := h
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  exact ⟨⟨p+u,by grind only⟩,⟨q+v,by grind only⟩⟩

theorem Hit.add {t : Nat} {z : Int} (h : Hit a r d s) (g : Hit a t d z) :
    Hit a (r+t) d (s*z) := by
  have k := C.mul h g
  simp only [Int.mul_zero,Int.zero_mul,Int.zero_add] at k
  exact k

theorem Hit.mult (h : Hit a r d 1) (k : Nat) : Hit a (r*k) d 1 := by
  induction k with
  | zero => rw [Nat.mul_zero]; exact exactC a 0 d
  | succ k ih =>
    rw [Nat.mul_succ]
    exact ih.add h

theorem Hit.odd (h : Hit a r d (-1)) (k : Nat) : Hit a (r*(2*k+1)) d (-1) := by
  have e : Hit a (r*2) d 1 := by rw [Nat.mul_two]; exact h.add h
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_one]
  exact (e.mult k).add h

theorem Hit.weaken (h : Hit a r d s) (he : e ∣ d) : Hit a r e s :=
  ⟨Int.dvd_trans (Int.ofNat_dvd.mpr he) h.1, Int.dvd_trans (Int.ofNat_dvd.mpr he) h.2⟩

theorem Hit.square (h : Hit a r d 1) (hd : d%2=0) : Hit a (r*2) (d*2) 1 := by
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := h
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero hd
  have hh : (d:Int) = 2*(k:Int) := by rw [hk, Int.natCast_mul]; rfl
  rw [Nat.mul_two]
  constructor
  · refine ⟨(k:Int)*(a*p*p + 2*p*q) + p, ?_⟩
    rw [Int.natCast_mul,(product a r r).1]
    change _ = (d:Int)*2 * _
    grind only
  · refine ⟨(k:Int)*(p*p+q*q)+q, ?_⟩
    rw [Int.natCast_mul,(product a r r).2]
    change _ = (d:Int)*2 * _
    grind only

theorem Hit.liftTwo (h : Hit a r 2 1) (k : Nat) :
    Hit a (r*2^k) (2^(k+1)) 1 := by
  induction k with
  | zero => rw [Nat.pow_zero,Nat.mul_one]; exact h
  | succ k ih =>
    rw [Nat.pow_succ 2 (k+1),Nat.pow_succ 2 k, ← Nat.mul_assoc]
    apply ih.square
    rw [Nat.pow_succ, Nat.mul_comm, Nat.mul_mod_right]

/-- Vanishing of (M^r + I)^2 modulo d. -/
def Flat (a : Int) (r d : Nat) :=
  (d:Int) ∣ a*U a r*U a r+2*U a r*(B a r+1) ∧
  (d:Int) ∣ U a r*U a r+(B a r+1)*(B a r+1)

theorem flat_two (ha : (d:Int) ∣ a*a+4) : Flat a 2 d := by
  have eu : U a 2 = a := by rw [us,u1,bs,u0]; grind only
  have eb : B a 2 = 1 := by rw [bs,u1]
  obtain ⟨z,hz⟩ := ha
  unfold Flat
  rw [eu,eb]
  exact ⟨⟨z*a,by grind only⟩,⟨z,by grind only⟩⟩

theorem flat_lift (h : Hit a r e (-1)) (hd : d ∣ e) : Flat a r (e*d) := by
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := h
  obtain ⟨k,hk⟩ := hd
  have hh : (e:Int) = (d:Int)*(k:Int) := by rw [hk, Int.natCast_mul]
  unfold Flat
  rw [Int.natCast_mul]
  exact ⟨⟨(k:Int)*(a*p*p+2*p*q),by grind only⟩,
         ⟨(k:Int)*(p*p+q*q),by grind only⟩⟩

theorem flat_step (h : Flat a r d) {j:Nat} (c k : Int)
    (g : C a j d (k * U a r) (c + k * (B a r+1))) :
    C a (j+r) d ((c-k) * U a r) (-c + (c-k) * (B a r+1)) := by
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := h
  apply (g.mul (exactC a r d)).adjust
  · exact ⟨k*p,by grind only⟩
  · exact ⟨k*q,by grind only⟩

theorem flat_even (h : Flat a r d) (k : Nat) :
    C a (r*(2*k)) d (-(2*(k:Int)) * U a r) (1 + -(2*(k:Int)) * (B a r+1)) := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Int.natCast_zero,Int.mul_zero,Int.neg_zero,Int.zero_mul,Int.add_zero]
    exact exactC a 0 d
  | succ k ih =>
    have h1 := flat_step h 1 (-(2*(k:Int))) ih
    have h2 := flat_step h (-1) (1 - -(2*(k:Int))) h1
    rw [show r*(2*(k+1)) = r*(2*k)+r+r by grind only,Int.natCast_add]
    apply h2.adjust
    · exact ⟨0,by grind only⟩
    · exact ⟨0,by grind only⟩

theorem odd_step (h : Flat a r (e*d)) (hd : d%2=1) (g : Hit a r e (-1)) :
    Hit a (r*d) (e*d) (-1) := by
  let k := d / 2
  have dk : d=2*k+1 := by unfold k; omega
  have di : (d:Int)=2*(k:Int)+1 := by omega
  have h1 := flat_step h 1 (-(2*(k:Int))) (flat_even h k)
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := g
  have e1 : r*d = r*(2*k)+r := by rw [dk,Nat.mul_succ]
  rw [e1]
  apply h1.adjust
  · refine ⟨p,?_⟩
    rw [Int.natCast_mul]
    grind only
  · refine ⟨q,?_⟩
    rw [Int.natCast_mul]
    grind only

theorem Hit.liftOdd (h : Hit a r d (-1)) (hd : d%2=1) (k : Nat) :
    Hit a (r*d^k) (d^(k+1)) (-1) := by
  induction k with
  | zero => simp only [Nat.pow_zero,Nat.mul_one,Nat.zero_add,Nat.pow_one]; exact h
  | succ k ih =>
    rw [Nat.pow_succ d (k+1),Nat.pow_succ d k, ← Nat.mul_assoc]
    apply odd_step _ hd ih
    apply flat_lift ih
    rw [Nat.pow_succ,Nat.mul_comm]
    exact Nat.dvd_mul_right _ _

theorem Hit.boost (h : Hit a r d (-1)) (hd : d%2=1) (k : Nat) :
    Hit a (r*d^k) (d^k) (-1) := by
  apply (h.liftOdd hd k).weaken
  rw [Nat.pow_succ]
  exact Nat.dvd_mul_right _ _

theorem discriminant (ha : (d:Int) ∣ a*a+4) (hd : d%2=1) (k : Nat) :
    Hit a (2*d^k) (d^k) (-1) := by
  have one : Hit a 2 1 (-1) := by unfold Hit C; simp
  have flat : Flat a 2 (1*d) := by rw [Nat.one_mul]; exact flat_two ha
  have start := odd_step flat hd one
  rw [Nat.one_mul] at start
  cases k with
  | zero => rw [Nat.pow_zero,Nat.mul_one]; exact one
  | succ j =>
    rw [Nat.pow_succ d j, Nat.mul_comm (d^j) d, ← Nat.mul_assoc]
    have g := start.liftOdd hd j
    rw [Nat.pow_succ d j, Nat.mul_comm (d^j) d] at g
    exact g

/-- false selects U and true selects V. -/
def W (a : Int) (v : Bool) (i : Nat) : Int := if v then V a i else U a i
def need (v : Bool) (n : Nat) : Int := if v then -sign n else sign n

theorem need_cases (v : Bool) (n : Nat) : need v n = 1 ∨ need v n = -1 := by
  cases v <;> by_cases he : n%2=0 <;> simp [need, sign, he]

theorem Hit.shift (h : Hit a r d s) (v : Bool) (n : Nat) :
    (d:Int) ∣ W a v (r+n) - s*W a v n := by
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := h
  cases v with
  | false =>
    change (d:Int) ∣ U a (r+n) - s*U a n
    refine ⟨a*p*U a n + p*B a n + q*U a n,?_⟩
    rw [(product a r n).1]
    grind only
  | true =>
    change (d:Int) ∣ V a (r+n) - s*V a n
    refine ⟨a*(a*p*U a n+p*B a n+q*U a n) + 2*(p*U a n+q*B a n),?_⟩
    unfold V
    rw [(product a r n).1,(product a r n).2]
    grind only

theorem Hit.reflect (h : Hit a (m+n) d s) (v : Bool) :
    (d:Int) ∣ W a v m + s * need v n * W a v n := by
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := h
  rw [(product a m n).1] at hp
  rw [(product a m n).2] at hq
  have hc := cassini a n
  have hs : sign n * sign n = 1 := by unfold sign; split <;> decide
  cases v with
  | false =>
    change (d:Int) ∣ U a m + s*sign n * U a n
    refine ⟨sign n*(p*B a n - q*U a n),?_⟩
    have h1 : sign n * U a m + s * U a n =
        (d:Int)*(p*B a n - q*U a n) := by grind only
    clear hp hq hc
    grind only
  | true =>
    change (d:Int) ∣ V a m + s * (-sign n) * V a n
    let c := p*(a*B a n - 2*U a n) + q*V a n
    have h1 : sign n * V a m - s * V a n = (d:Int)*c := by
      unfold c V
      grind only
    clear hp hq hc
    exact ⟨sign n * c, by grind only⟩

theorem Hit.finish (v : Bool) (h : Hit a (m+n) d (need v n)) :
    (d:Int) ∣ W a v m + W a v n := by
  have g := h.reflect v
  rcases need_cases v n with e|e <;> rw [e] at g <;> simpa using g

theorem merge {z : Int} {t : Nat} (eq : t = r*d) (co : Nat.Coprime r d)
    (h : (r:Int) ∣ z) (g : (d:Int) ∣ z) : (t:Int) ∣ z := by
  rw [eq,Int.ofNat_dvd_left]
  exact co.mul_dvd_of_dvd_of_dvd (Int.ofNat_dvd_left.mp h) (Int.ofNat_dvd_left.mp g)

theorem coprime2 (hd : d%2=1) : Nat.Coprime 2 d := by
  change Nat.gcd 2 d = 1
  rw [Nat.gcd_rec,hd]
  decide

/-- Changing the parameter by a multiple of d does not change the sequence mod d. -/
theorem changeA {b : Int} (h : (d:Int) ∣ a-b) (j : Nat) :
    (d:Int) ∣ U a j - U b j ∧ (d:Int) ∣ B a j - B b j := by
  induction j with
  | zero => simp [u0,b0]
  | succ j ih =>
    obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := ih
    obtain ⟨z,hz⟩ := h
    rw [us,us,bs,bs]
    exact ⟨⟨z*U a j+b*p+q,by grind only⟩,⟨p,hp⟩⟩

theorem reduceA {b : Int} (h : (d:Int) ∣ a-b) (g : Hit b r d s) :
    Hit a r d s :=
  C.adjust (exactC a r d)
    (by obtain ⟨i,hi⟩ := (changeA h r).1; obtain ⟨j,hj⟩ := g.1
        exact ⟨i+j,by grind only⟩)
    (by obtain ⟨i,hi⟩ := (changeA h r).2; obtain ⟨j,hj⟩ := g.2
        exact ⟨i+j,by grind only⟩)

theorem even2 (ha : a%2=0) : Hit a 2 2 1 := by
  apply reduceA (b:=0)
  · change (2:Int) ∣ a-0
    omega
  · unfold Hit C; decide +kernel

theorem odd2 (ha : a%2=1) : Hit a 3 2 1 := by
  apply reduceA (b:=1)
  · change (2:Int) ∣ a-1
    omega
  · unfold Hit C; decide +kernel

theorem neg3 (ha : a%3≠0) : Hit a 4 3 (-1) := by
  rcases show a%3=1 ∨ a%3=2 by omega with e|e
  · apply reduceA (b:=1)
    · change (3:Int) ∣ a-1
      omega
    · unfold Hit C; decide +kernel
  · apply reduceA (b:=2)
    · change (3:Int) ∣ a-2
      omega
    · unfold Hit C; decide +kernel

theorem pos3 (a:Int) : Hit a 8 3 1 := by
  by_cases h : a%3=0
  · apply reduceA (b:=0)
    · change (3:Int) ∣ a-0
      omega
    · unfold Hit C; decide +kernel
  · exact (neg3 h).add (neg3 h)

theorem six (a : Int) : Hit a 6 2 1 := by
  rcases Int.emod_two_eq a with h|h
  · exact (even2 h).mult 3
  · exact (odd2 h).mult 2

/-- A prescribed total t works whenever m+n=t and m is larger than n. -/
def Works (a : Int) (v : Bool) (n t : Nat) :=
  ∀ m : Nat, n < m → m+n=t → ((m+n:Nat):Int) ∣ W a v m + W a v n

def Endless (a : Int) (v : Bool) (n : Nat) :=
  ∀ L : Nat, ∃ m : Nat, n < m ∧ L < m ∧ (m:Int) + (n:Int) ∣ W a v m + W a v n

variable {v : Bool}

theorem infinite_of_works (h : ∀ K : Nat, ∃ t : Nat, K < t ∧ Works a v n t) :
    Endless a v n := by
  intro L
  obtain ⟨t,ht,hw⟩ := h (2*n+L)
  refine ⟨t-n,by omega,by omega,?_⟩
  rw [← Int.natCast_add]
  exact hw (t-n) (by omega) (by omega)

theorem positive_rule (h : need v n = 1) (j : Nat) : Works a v n (3*2^(j+3)) := by
  intro m _ eq
  apply merge eq ((show Nat.Coprime 3 2 by decide).pow_right _)
  · apply Hit.finish v
    rw [eq,h,show 3*2^(j+3)=8*(3*2^j) by rw [Nat.pow_add]; grind only]
    exact (pos3 a).mult _
  · apply Hit.finish v
    rw [eq,h,show 3*2^(j+3)=6*2^(j+2) by rw [Nat.pow_succ 2 (j+2)]; grind only]
    exact (six a).liftTwo (j+2)

theorem even_rule (h : need v n = -1) (ha : a%3 ≠ 0)
    (hw : (2:Int) ∣ W a v n) (j : Nat) : Works a v n (4*3^(j+1)) := by
  intro m _ eq
  apply merge eq ((show Nat.Coprime 4 3 by decide).pow_right _)
  · have g : Hit a (m+n) 4 1 := by
      rw [eq,show 4*3^(j+1)=12*3^j by rw [Nat.pow_succ]; grind only]
      exact ((six a).square (by decide)).mult _
    have g1 := g.reflect v
    rw [h] at g1
    change (4:Int) ∣ _ at g1 ⊢
    omega
  · apply Hit.finish v
    rw [eq,h]
    exact (neg3 ha).boost (by decide) _

theorem alt_rule (h : need v n = -1) (hd : d%2 = 1) (ha : (d:Int) ∣ a*a+4)
    (k : Nat) (ok : a%2=0 ∨ d^k%3=n%3) : Works a v n (2*d^k) := by
  intro m lt eq
  apply merge eq ((coprime2 hd).pow_right k)
  · have g : Hit a (m-n) 2 1 := by
      rcases Int.emod_two_eq a with he|ho
      · rw [show m-n=2*((m-n)/2) by omega]
        exact (even2 he).mult _
      · rw [show m-n=3*((m-n)/3) by omega]
        exact (odd2 ho).mult _
    have g1 := g.shift v n
    rw [Nat.sub_add_cancel (Nat.le_of_lt lt)] at g1
    change (2:Int) ∣ _ at g1 ⊢
    omega
  · apply Hit.finish v
    rw [h,eq]
    exact discriminant ha hd k

theorem period_rule {p c r : Nat}
    (h : need v n = -1) (ho : p%2=1) (hc : Nat.Coprime c p)
    (g : Hit a c p (-1)) (f : Hit a r c (-1))
    (k : Nat) (e : ∀ b : Nat, n < b → b+n=c*p^k → ∃ q, b-n=r*(2*q+1)) :
    Works a v n (c*p^k) := by
  intro m lt eq
  apply merge eq (hc.pow_right _)
  · obtain ⟨q,hq⟩ := e m lt eq
    have j := (f.odd q).shift v n
    rw [← hq,Nat.sub_add_cancel (Nat.le_of_lt lt)] at j
    simpa using j
  · apply Hit.finish v
    rw [eq,h]
    exact g.boost ho k

theorem cycle (p c u j b : Nat) (h : p^u % c = 1) (hc : 1 < c) :
    p^(u*j+b) % c = p^b % c := by
  have he : p^(u*j)%c=1 := by
    rw [Nat.pow_mul,Nat.pow_mod,h,Nat.one_pow,Nat.mod_eq_of_lt hc]
  rw [Nat.pow_add,Nat.mul_mod,he,Nat.one_mul,Nat.mod_mod]

theorem pow4 {p : Nat} (h : p%4=1) (k : Nat) : p^k%4=1 := by
  rw [Nat.pow_mod,h,Nat.one_pow]

theorem choose37 (hn : n%5 ≠ 0) (K : Nat) :
    ∃ k : Nat, K ≤ k ∧ (57*37^k)%5 = n%5 := by
  have e (b:Nat) : (57*37^(4*K+b))%5 = (57%5*(37^b%5))%5 := by
    rw [Nat.mul_mod,cycle 37 5 4 K b (by decide) (by decide)]
  rcases show n%5=2 ∨ n%5=4 ∨ n%5=3 ∨ n%5=1 by omega with h|h|h|h
  · exact ⟨4*K+0,by omega,by rw [e,h]⟩
  · exact ⟨4*K+1,by omega,by rw [e,h]⟩
  · exact ⟨4*K+2,by omega,by rw [e,h]⟩
  · exact ⟨4*K+3,by omega,by rw [e,h]⟩

/-- The Pell parameters need an additional construction for the U sequence. -/
theorem pell (ha : a=2 ∨ a= -2) (hn : n%2=1) : Endless a false n := by
  have h : need false n = -1 := by simp [need,sign,hn]
  have s1 : Hit a 6 5 (-1) := by rcases ha with e|e <;> rw [e] <;> unfold Hit C <;> decide +kernel
  have s2 : Hit a 4 6 (-1) := by rcases ha with e|e <;> rw [e] <;> unfold Hit C <;> decide +kernel
  have s3 : Hit a 114 5 (-1) := by exact s1.odd 9
  have s4 : Hit a 114 37 (-1) := by rcases ha with e|e <;> rw [e] <;> unfold Hit C <;> decide +kernel
  have s5 : Hit a 20 114 (-1) := by rcases ha with e|e <;> rw [e] <;> unfold Hit C <;> decide +kernel
  apply infinite_of_works
  intro K
  have h5 : K+1 < 5^(K+1) := Nat.lt_pow_self (by decide)
  have m5 := pow4 (p:=5) (by decide) (K+1)
  by_cases h1 : n%4=1
  · refine ⟨6*5^(K+1), by omega, period_rule h (by decide) (by decide) s1 s2 _ ?_⟩
    intro b lt eq
    exact ⟨(b-n)/8,by omega⟩
  by_cases h2 : n%5=0
  · have z5 : 5^(K+1)%5 = 0 := by rw [Nat.pow_succ,Nat.mul_comm,Nat.mul_mod_right]
    refine ⟨114*5^(K+1), by omega, period_rule h (by decide) (by decide) s3 s5 _ ?_⟩
    intro b lt eq
    exact ⟨(b-n)/40,by omega⟩
  · obtain ⟨k,hk,he⟩ := choose37 h2 K
    have m37 := pow4 (p:=37) (by decide) k
    have h37 : k < 37^k := Nat.lt_pow_self (by decide)
    refine ⟨114*37^k, by omega, period_rule h (by decide) (by decide) s4 s5 _ ?_⟩
    intro b lt eq
    exact ⟨(b-n)/40,by omega⟩

theorem factor_even (hea : a%2=0) (hne : a≠0) (hp : ¬(a=2 ∨ a= -2)) :
    ∃ d : Nat, 1 < d ∧ d%2=1 ∧ (d:Int) ∣ a*a+4 := by
  let z := a.natAbs / 2
  have ez : a.natAbs = 2*z := by unfold z; omega
  have hz : 2 ≤ z := by omega
  have sz : 4 ≤ z*z := Nat.mul_le_mul hz hz
  have dv : a.natAbs*a.natAbs + 4 = 4*(z*z+1) := by rw [ez]; grind only
  have hc (d:Nat) (h : d ∣ (z*z+1)) : (d:Int) ∣ a*a+4 := by
    have ha : d ∣ a.natAbs*a.natAbs+4 := by
      rw [dv]
      exact Nat.dvd_mul_left_of_dvd h 4
    have hh := Int.ofNat_dvd.mpr ha
    rw [Int.natCast_add, Int.natAbs_mul_self] at hh
    exact hh
  by_cases h : z%2=0
  · have hi : (z*z)%2=0 := by rw [Nat.mul_mod,h]
    exact ⟨z*z+1, by omega, by omega, hc _ (Nat.dvd_refl _)⟩
  · have hi : (z*z)%4=1 := by
      rw [Nat.mul_mod]
      rcases show z%4=1 ∨ z%4=3 by omega with e|e <;> rw [e] <;> decide
    refine ⟨(z*z+1)/2, by omega, by omega, hc _ ?_⟩
    exact ⟨2,by omega⟩

theorem odd_case (ha : a%2=1) (h3 : a%3≠0) (h : need v n = -1) :
    Endless a v n := by
  by_cases hm : n%3=0
  · have hn : Hit a n 2 1 := by
      rw [show n=3*(n/3) by omega]
      exact (odd2 ha).mult _
    have hw : (2:Int) ∣ W a v n := by
      have hg := hn.shift v 0
      rw [Nat.add_zero] at hg
      change (2:Int) ∣ _ at hg
      cases v <;> simp [W,u0,v0] at hg ⊢ <;> omega
    apply infinite_of_works
    intro K
    have ht : K+1 < 3^(K+1) := Nat.lt_pow_self (by decide)
    exact ⟨4*3^(K+1), by omega, even_rule h h3 hw K⟩
  let d := a.natAbs*a.natAbs+4
  have he : (d:Int) = a*a+4 := by
    unfold d
    rw [Int.natCast_add,Int.natAbs_mul_self]
    rfl
  have h2 : d%2=1 := by
    have h0 : a.natAbs%2=1 := by omega
    have h1 : (a.natAbs*a.natAbs)%2=1 := by rw [Nat.mul_mod,h0]
    unfold d
    omega
  have hrem : d%3=2 := by
    have h0 : a.natAbs%3=1 ∨ a.natAbs%3=2 := by omega
    have h1 : (a.natAbs*a.natAbs)%3=1 := by
      rw [Nat.mul_mod]
      rcases h0 with e|e <;> rw [e] <;> decide
    unfold d
    omega
  have hd : 1<d := by unfold d; omega
  have hdiv : (d:Int) ∣ a*a+4 := by rw [he]; exact Int.dvd_refl _
  have cycle2 : d^2%3=1 := by rw [Nat.pow_mod,hrem]
  apply infinite_of_works
  intro K
  by_cases hr : n%3=1
  · have hpow : 2*K+0 < d^(2*K+0) := Nat.lt_pow_self hd
    refine ⟨2*d^(2*K+0),by omega,alt_rule h h2 hdiv _ (Or.inr ?_)⟩
    rw [cycle d 3 2 K 0 cycle2 (by decide),hr,Nat.pow_zero]
  · have hpow : 2*K+1 < d^(2*K+1) := Nat.lt_pow_self hd
    refine ⟨2*d^(2*K+1),by omega,alt_rule h h2 hdiv _ (Or.inr ?_)⟩
    rw [cycle d 3 2 K 1 cycle2 (by decide), Nat.pow_one,hrem]
    omega

theorem both (a : Int) (v : Bool) (n : Nat) (nz : a ≠ 0) (ha : a%6 ≠ 3) :
    Endless a v n := by
  rcases need_cases v n with h|h
  · apply infinite_of_works
    intro K
    have ht : K+3 < 2^(K+3) := Nat.lt_two_pow_self
    exact ⟨3*2^(K+3), by omega, positive_rule h K⟩
  rcases Int.emod_two_eq a with e|e
  · by_cases hp : a=2 ∨ a= -2
    · cases v with
      | false =>
        apply pell hp
        change sign n = -1 at h
        unfold sign at h
        split at h <;> omega
      | true =>
        have h3 : a%3≠0 := by omega
        have hw : (2:Int) ∣ W a true n := by
          change (2:Int) ∣ a*U a n+2*B a n
          exact Int.dvd_add (Int.dvd_mul_of_dvd_left (by omega)) (Int.dvd_mul_right _ _)
        apply infinite_of_works
        intro K
        have ht : K+1 < 3^(K+1) := Nat.lt_pow_self (by decide)
        exact ⟨4*3^(K+1), by omega, even_rule h h3 hw K⟩
    · obtain ⟨d,hd,ho,hdiv⟩ := factor_even e nz hp
      apply infinite_of_works
      intro K
      have gt : K < d^K := Nat.lt_pow_self hd
      exact ⟨2*d^K,by omega,alt_rule h ho hdiv K (Or.inl e)⟩
  · exact odd_case e (by omega) h

/-- Unbounded solutions for the first Lucas sequence, the corrected A247937. -/
theorem first_kind (a : Int) (ha : a ≠ 0) (ha6 : a%6 ≠ 3) (n L : Nat) :
    ∃ m : Nat, n < m ∧ L < m ∧ (m:Int)+(n:Int) ∣ U a m + U a n :=
  both a false n ha ha6 L

/-- Unbounded solutions for the second Lucas sequence, the corrected A247940. -/
theorem second_kind (a : Int) (ha : a ≠ 0) (ha6 : a%6 ≠ 3) (n L : Nat) :
    ∃ m : Nat, n < m ∧ L < m ∧ (m:Int)+(n:Int) ∣ V a m + V a n :=
  both a true n ha ha6 L

theorem fibonacci (n L : Nat) :
    ∃ m : Nat, n < m ∧ L < m ∧ (m:Int)+(n:Int) ∣ U 1 m + U 1 n :=
  first_kind 1 (by decide) (by decide) n L

theorem lucas (n L : Nat) :
    ∃ m : Nat, n < m ∧ L < m ∧ (m:Int)+(n:Int) ∣ V 1 m + V 1 n :=
  second_kind 1 (by decide) (by decide) n L

/-- At A = 0 both original universal statements fail. -/
theorem zero_values (m : Nat) :
    (U 0 m = 0 ∨ U 0 m = 1) ∧ (V 0 m = 0 ∨ V 0 m = 2) := by
  have aux (j : Nat) : (U 0 j = 0 ∧ B 0 j = 1) ∨ (U 0 j = 1 ∧ B 0 j = 0) := by
    induction j with
    | zero => exact Or.inl ⟨rfl,rfl⟩
    | succ j ih =>
      rw [us,bs]
      rcases ih with ⟨p,q⟩|⟨p,q⟩ <;> simp [p,q]
  rcases aux m with ⟨p,q⟩|⟨p,q⟩ <;> simp [V,p,q]

theorem zero_first (m : Nat) (hm : m > 0) :
    ¬ ((m:Int)+3 ∣ U 0 m + U 0 3) := by
  have h := (zero_values m).1
  have e : U 0 3 = 1 := by decide +kernel
  intro g
  have d : ((m+3:Nat):Int) ∣ U 0 m + U 0 3 := by simpa using g
  have hh := Nat.le_of_dvd (by omega : 0 < (U 0 m + U 0 3).natAbs) (Int.ofNat_dvd_left.mp d)
  omega

theorem zero_second (m : Nat) (hm : m > 0) :
    ¬ ((m:Int)+4 ∣ V 0 m + V 0 4) := by
  have h := (zero_values m).2
  have e : V 0 4 = 2 := by decide +kernel
  intro g
  have d : ((m+4:Nat):Int) ∣ V 0 m + V 0 4 := by simpa using g
  have hh := Nat.le_of_dvd (by omega : 0 < (V 0 m + V 0 4).natAbs) (Int.ofNat_dvd_left.mp d)
  omega

#check first_kind
#check second_kind
#check fibonacci
#check lucas
#check zero_first
#check zero_second

/-- Four geometric families suffice in the classical case A=1. -/
theorem families (v : Bool) (n : Nat) :
    ∃ c p : Nat, 0<c ∧ c≤24 ∧ 1<p ∧ p≤25 ∧ ∀ j : Nat, Works 1 v n (c*p^j) := by
  rcases need_cases v n with h|h
  · refine ⟨24,2,by decide,by decide,by decide,by decide,?_⟩
    intro j
    rw [show 24*2^j=3*2^(j+3) by rw [Nat.pow_add]; grind only]
    exact positive_rule h j
  by_cases hm : n%3=0
  · have hn : Hit 1 n 2 1 := by
      rw [show n=3*(n/3) by omega]
      exact (odd2 (by decide)).mult _
    have hw : (2:Int) ∣ W 1 v n := by
      have hg := hn.shift v 0
      rw [Nat.add_zero] at hg
      change (2:Int) ∣ _ at hg
      cases v <;> simp [W,u0,v0] at hg ⊢ <;> omega
    refine ⟨12,3,by decide,by decide,by decide,by decide,?_⟩
    intro j
    rw [show 12*3^j=4*3^(j+1) by rw [Nat.pow_succ]; grind only]
    exact even_rule h (by decide) hw j
  by_cases he : n%3=1
  · refine ⟨2,25,by decide,by decide,by decide,by decide,?_⟩
    intro j
    rw [show 25^j=5^(2*j+0) by rw [Nat.add_zero,Nat.pow_mul]]
    apply alt_rule h (by decide) (by decide)
    exact Or.inr (by rw [cycle 5 3 2 j 0 (by decide) (by decide),he])
  · refine ⟨10,25,by decide,by decide,by decide,by decide,?_⟩
    intro j
    have ep : 25^j=5^(2*j) := by rw [Nat.pow_mul]
    rw [show 10*25^j=2*5^(2*j+1) by rw [ep,Nat.pow_succ]; grind only]
    apply alt_rule h (by decide) (by decide)
    have hr : n%3=2 := by omega
    exact Or.inr (by rw [cycle 5 3 2 j 1 (by decide) (by decide),hr])

theorem classical_bound (v : Bool) (n : Nat) (hn : 0<n) :
    ∃ m : Nat, n < m ∧ m ≤ 49*n ∧ (m:Int)+(n:Int) ∣ W 1 v m + W 1 v n := by
  obtain ⟨c,p,hc,hc',hp,hp',hw⟩ := families v n
  have aux (i : Nat) (hi : 2*n < c*p^i) :
      ∃ j : Nat, 2*n < c*p^j ∧ c*p^j ≤ 50*n := by
    induction i with
    | zero =>
      refine ⟨0,hi,?_⟩
      rw [Nat.pow_zero,Nat.mul_one]
      omega
    | succ i ih =>
      by_cases he : 2*n < c*p^i
      · exact ih he
      · refine ⟨i+1,hi,?_⟩
        rw [Nat.pow_succ,←Nat.mul_assoc]
        have hu := Nat.mul_le_mul (Nat.le_of_not_lt he) hp'
        omega
  have hi := Nat.lt_pow_self (n:=2*n) hp
  obtain ⟨j,hj,hu⟩ := aux (2*n) (Nat.lt_of_lt_of_le hi (Nat.le_mul_of_pos_left _ hc))
  refine ⟨c*p^j-n,by omega,by omega,?_⟩
  rw [← Int.natCast_add]
  exact hw j _ (by omega) (by omega)

#check classical_bound
end LucasSums
