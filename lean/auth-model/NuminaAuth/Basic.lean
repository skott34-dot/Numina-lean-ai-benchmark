/-
  Numina authorization model — Lean 4 scaffold (v0.1.0, 2026-10-20).

  Scope and honesty notes:
  * This file models the *authorization logic* of draft-kott-numina-pair-binding:
    the universal pair, claims at revisions, and the draft's discipline of
    separate trust (authenticity) and freshness checks feeding a bounded
    acceptance decision.
  * Ed25519 itself is NOT formalized here. Signature verification enters as an
    oracle parameter, and canonical encoding enters through explicit
    hypotheses (e.g. injectivity). Every theorem below is proved; assumptions
    are named in the theorem statements, never hidden in axioms.
  * Roadmap, updated Oct 22, 2026: a concrete length-prefixed canonical
    encoding with a proved injectivity lemma is now in the Oct 22 section
    below, in bounded form (each component under 256 bytes); remaining:
    the full claim lifecycle of the draft's Sections 5–6; correspondence
    with the NCPS manuscript's authorization model; the LP certificate
    checker (separate from this authorization model).
-/

namespace NuminaAuth

/-- A cryptographic hash value, modeled abstractly as a list of bytes. -/
abbrev Hash := List UInt8

/-- An Ed25519 public key, modeled abstractly as a list of bytes. -/
abbrev PublicKey := List UInt8

/-- An Ed25519 signature, modeled abstractly as a list of bytes. -/
abbrev Signature := List UInt8

/-- A software artifact bound into the pair, identified by its commitment. -/
structure Artifact where
  commitment : Hash
  deriving DecidableEq, Repr

/-- The universal pair: two artifacts, each keeping its own attribution.
    One object for verification; two sources in fact. -/
structure Companion where
  source1 : Artifact
  source2 : Artifact
  attribution1 : String
  attribution2 : String
  deriving DecidableEq, Repr

/-- A claim about a companion, made at a stated revision. -/
structure Claim where
  subject : Companion
  statement : String
  revision : Nat
  deriving DecidableEq, Repr

/-- The outcomes of the draft's separate checks, kept as independent fields
    so the logic cannot conflate them: `sigValid` and `signerAuthorized`
    concern authenticity; `revisionCurrent` concerns freshness. -/
structure Checks where
  sigValid : Bool
  signerAuthorized : Bool
  revisionCurrent : Bool
  deriving DecidableEq, Repr

/-- Authenticity: the signature verifies and the signer is authorized. -/
def authentic (k : Checks) : Bool :=
  k.sigValid && k.signerAuthorized

/-- Freshness: the claim's revision is the current one. -/
def fresh (k : Checks) : Bool :=
  k.revisionCurrent

/-- Bounded acceptance: accept only what is both authentic and fresh. -/
def accept (k : Checks) : Bool :=
  authentic k && fresh k

/-- Acceptance is exactly the conjunction of the two separate checks. -/
theorem accept_iff (k : Checks) :
    accept k = true ↔ authentic k = true ∧ fresh k = true := by
  simp [accept]

/-- Soundness: whatever is accepted is authentic and fresh. -/
theorem accept_sound (k : Checks) (h : accept k = true) :
    authentic k = true ∧ fresh k = true :=
  (accept_iff k).mp h

/-- Separation, direction one: a submission can be authentic yet stale,
    and bounded acceptance then rejects it. Authenticity does not
    imply freshness — the draft's Section 6 discipline, as a theorem. -/
theorem authentic_not_fresh :
    ∃ k : Checks, authentic k = true ∧ fresh k = false ∧ accept k = false :=
  ⟨{ sigValid := true, signerAuthorized := true, revisionCurrent := false },
   rfl, rfl, rfl⟩

/-- Separation, direction two: a submission can be fresh yet inauthentic,
    and bounded acceptance then rejects it. -/
theorem fresh_not_authentic :
    ∃ k : Checks, fresh k = true ∧ authentic k = false ∧ accept k = false :=
  ⟨{ sigValid := false, signerAuthorized := true, revisionCurrent := true },
   rfl, rfl, rfl⟩

/-- An authorization policy: which signers may speak, and the current
    revision a claim must name to count as fresh. -/
structure Policy where
  authorizedSigners : List PublicKey
  currentRevision : Nat
  deriving Repr

/-- Run the separate checks for a claim under a policy. Signature
    verification and canonical encoding are parameters: the oracle and
    the encoding are interfaces, not trusted code inside the model. -/
def runChecks (verify : PublicKey → List UInt8 → Signature → Bool)
    (encode : Companion → List UInt8) (p : Policy)
    (signer : PublicKey) (cl : Claim) (sig : Signature) : Checks :=
  { sigValid := verify signer (encode cl.subject) sig,
    signerAuthorized := p.authorizedSigners.contains signer,
    revisionCurrent := cl.revision == p.currentRevision }

/-- The acceptance decision for a submitted claim. -/
def decide (verify : PublicKey → List UInt8 → Signature → Bool)
    (encode : Companion → List UInt8) (p : Policy)
    (signer : PublicKey) (cl : Claim) (sig : Signature) : Bool :=
  accept (runChecks verify encode p signer cl sig)

/-- End-to-end soundness of the decision procedure, inherited from the
    acceptance logic: a claim that is decided in is authentic and fresh
    under the checks that were actually run. -/
theorem decide_sound (verify : PublicKey → List UInt8 → Signature → Bool)
    (encode : Companion → List UInt8) (p : Policy)
    (signer : PublicKey) (cl : Claim) (sig : Signature)
    (h : decide verify encode p signer cl sig = true) :
    authentic (runChecks verify encode p signer cl sig) = true ∧
    fresh (runChecks verify encode p signer cl sig) = true :=
  accept_sound _ h

/-- No re-binding: under an injective canonical encoding, one issued byte
    string names at most one companion. The cryptography enters only
    through the injectivity hypothesis; the logic is proved. -/
theorem no_rebind {encode : Companion → List UInt8}
    (hinj : Function.Injective encode)
    {c c' : Companion} {issued : List UInt8}
    (h : encode c = issued) (h' : encode c' = issued) : c = c' :=
  hinj (h.trans h'.symm)

/-
  Next authorization lemmas — Oct 22, 2026.
  Ed25519 itself is still NOT formalized: verification enters as an
  oracle, now refined with an explicit soundness interface, and the
  canonical encoding is now concrete, in bounded form.
  Bound: each component is under 256 bytes. That covers 32-byte
  commitments and short attributions; it is stated, not hidden.
-/

/-- A refined signing oracle: verification plus what it means.
    `sound` says a true verification is evidence of a valid signature;
    it does not prove any real-world Ed25519 fact. -/
structure SigningOracle where
  verify : PublicKey → List UInt8 → Signature → Bool
  valid : PublicKey → List UInt8 → Signature → Prop
  sound : ∀ pk msg sig, verify pk msg sig = true → valid pk msg sig

/-- The signature-valid field of the checks is exactly the oracle call. -/
theorem runChecks_sigValid_eq_verify (o : SigningOracle)
    (encode : Companion → List UInt8) (p : Policy)
    (signer : PublicKey) (cl : Claim) (sig : Signature) :
    (runChecks o.verify encode p signer cl sig).sigValid =
      o.verify signer (encode cl.subject) sig :=
  rfl

/-- If the checks say the signature is valid, the refined oracle's
    validity predicate holds for exactly that signer, message, and sig. -/
theorem oracle_sigValid_sound (o : SigningOracle)
    (encode : Companion → List UInt8) (p : Policy)
    (signer : PublicKey) (cl : Claim) (sig : Signature)
    (h : (runChecks o.verify encode p signer cl sig).sigValid = true) :
    o.valid signer (encode cl.subject) sig :=
  o.sound signer (encode cl.subject) sig h

/-- A decided-in claim is valid under the refined oracle, and fresh. -/
theorem decide_oracle_sound (o : SigningOracle)
    (encode : Companion → List UInt8) (p : Policy)
    (signer : PublicKey) (cl : Claim) (sig : Signature)
    (h : decide o.verify encode p signer cl sig = true) :
    o.valid signer (encode cl.subject) sig ∧
    fresh (runChecks o.verify encode p signer cl sig) = true := by
  have hsound := decide_sound o.verify encode p signer cl sig h
  obtain ⟨hauth, hfresh⟩ := hsound
  have hsig : (runChecks o.verify encode p signer cl sig).sigValid = true := by
    simp [authentic] at hauth
    exact hauth.1
  exact ⟨oracle_sigValid_sound o encode p signer cl sig hsig, hfresh⟩

/-- Oracle refinement is monotone for acceptance: if every signature
    the first oracle accepts is also accepted by the second, then a
    claim decided in under the first is decided in under the second.
    The policy and the claim do not change, so authorization and
    freshness carry over unchanged. -/
theorem oracle_refines_decide {o₁ o₂ : SigningOracle}
    (href : ∀ pk msg sig, o₁.verify pk msg sig = true →
      o₂.verify pk msg sig = true)
    (encode : Companion → List UInt8) (p : Policy)
    (signer : PublicKey) (cl : Claim) (sig : Signature)
    (h : decide o₁.verify encode p signer cl sig = true) :
    decide o₂.verify encode p signer cl sig = true := by
  have hsound := decide_sound o₁.verify encode p signer cl sig h
  obtain ⟨hauth, hfresh⟩ := hsound
  have hsig1 : (runChecks o₁.verify encode p signer cl sig).sigValid = true := by
    have hh := hauth
    simp only [authentic, Bool.and_eq_true] at hh
    exact hh.1
  have hsa1 : (runChecks o₁.verify encode p signer cl sig).signerAuthorized = true := by
    have hh := hauth
    simp only [authentic, Bool.and_eq_true] at hh
    exact hh.2
  have hsig2 : (runChecks o₂.verify encode p signer cl sig).sigValid = true :=
    href signer (encode cl.subject) sig hsig1
  have hauth2 : authentic (runChecks o₂.verify encode p signer cl sig) = true := by
    simp only [authentic, Bool.and_eq_true]
    exact ⟨hsig2, hsa1⟩
  have hfresh2 : fresh (runChecks o₂.verify encode p signer cl sig) = true := hfresh
  show accept (runChecks o₂.verify encode p signer cl sig) = true
  simp only [accept, Bool.and_eq_true]
  exact ⟨hauth2, hfresh2⟩

/-- Length-prefixed encoding of one byte list: one length byte, then
    the bytes themselves. The length byte is meaningful only under
    the under-256 bound used below. -/
def encodeBytes (xs : List UInt8) : List UInt8 :=
  UInt8.ofNat xs.length :: xs

/-- The length byte of a short list recovers its length. -/
theorem uint8_ofNat_toNat_of_lt {n : Nat} (h : n < 256) :
    (UInt8.ofNat n).toNat = n := by
  have h2 : ((OfNat.ofNat n : UInt8).toNat) = n % 2 ^ 8 := UInt8.toNat_ofNat
  rw [show (2 : Nat) ^ 8 = 256 from rfl] at h2
  rw [Nat.mod_eq_of_lt h] at h2
  exact h2

/-- A length-prefixed block determines its own bytes, with no bound
    needed: equality of the prefixed blocks gives equality of tails. -/
theorem encodeBytes_injective {xs ys : List UInt8}
    (h : encodeBytes xs = encodeBytes ys) : xs = ys :=
  (List.cons.inj h).2

/-- Splitting one length-prefixed block off the front of a concatenation:
    under the length bound, the first block and the remainder are each
    determined. This is the workhorse for the companion encoding. -/
theorem encodeBytes_append_inj {xs ys rest rest' : List UInt8}
    (hx : xs.length < 256) (hy : ys.length < 256)
    (h : encodeBytes xs ++ rest = encodeBytes ys ++ rest') :
    xs = ys ∧ rest = rest' := by
  simp only [encodeBytes, List.cons_append] at h
  obtain ⟨hhead, htail⟩ := List.cons.inj h
  have hlen : xs.length = ys.length := by
    have hnat := congrArg UInt8.toNat hhead
    rw [uint8_ofNat_toNat_of_lt hx, uint8_ofNat_toNat_of_lt hy] at hnat
    exact hnat
  exact List.append_inj htail hlen

/-- Attribution bytes: the UTF-8 bytes of a string, as a list. -/
def attributionBytes (s : String) : List UInt8 :=
  s.toUTF8.data.toList

/-- Attribution bytes determine the string. -/
theorem attributionBytes_injective {s t : String}
    (h : attributionBytes s = attributionBytes t) : s = t := by
  have h3 : s.toUTF8.data = t.toUTF8.data := Array.toList_inj.mp h
  have h4 : s.toUTF8 = t.toUTF8 := ByteArray.ext h3
  exact String.toByteArray_inj.mp h4

/-- Concrete canonical encoding of a companion: four length-prefixed
    blocks, in order — source 1, source 2, attribution 1, attribution 2. -/
def encodeCompanion (c : Companion) : List UInt8 :=
  encodeBytes c.source1.commitment ++
    (encodeBytes c.source2.commitment ++
      (encodeBytes (attributionBytes c.attribution1) ++
        encodeBytes (attributionBytes c.attribution2)))

/-- A companion whose every component is under 256 bytes. -/
def CompanionBounded (c : Companion) : Prop :=
  c.source1.commitment.length < 256 ∧
  c.source2.commitment.length < 256 ∧
  (attributionBytes c.attribution1).length < 256 ∧
  (attributionBytes c.attribution2).length < 256

/-- The concrete encoding is injective on bounded companions.
    This discharges the injectivity hypothesis of `no_rebind` for
    this encoding, in bounded form — the bound is part of the theorem. -/
theorem encodeCompanion_injective {c c' : Companion}
    (hb : CompanionBounded c) (hb' : CompanionBounded c')
    (h : encodeCompanion c = encodeCompanion c') : c = c' := by
  obtain ⟨hs1, hs2, ha1, ha2⟩ := hb
  obtain ⟨hs1', hs2', ha1', ha2'⟩ := hb'
  obtain ⟨⟨sc1⟩, ⟨sc2⟩, att1, att2⟩ := c
  obtain ⟨⟨sc1'⟩, ⟨sc2'⟩, att1', att2'⟩ := c'
  simp only [encodeCompanion] at h
  -- first block
  obtain ⟨e1, erest1⟩ := encodeBytes_append_inj hs1 hs1' h
  -- second block
  obtain ⟨e2, erest2⟩ := encodeBytes_append_inj hs2 hs2' erest1
  -- third block
  obtain ⟨e3, erest3⟩ := encodeBytes_append_inj ha1 ha1' erest2
  -- fourth block: remainder is exactly the fourth prefixed block
  have e4 : attributionBytes att2 = attributionBytes att2' := by
    have := encodeBytes_injective erest3
    exact this
  have eatt1 : att1 = att1' := attributionBytes_injective e3
  have eatt2 : att2 = att2' := attributionBytes_injective e4
  dsimp only at e1 e2
  simp only [Companion.mk.injEq, Artifact.mk.injEq]
  exact ⟨e1, e2, eatt1, eatt2⟩

/-- No re-binding for the concrete encoding, in bounded form. -/
theorem no_rebind_concrete {c c' : Companion} {issued : List UInt8}
    (hb : CompanionBounded c) (hb' : CompanionBounded c')
    (h : encodeCompanion c = issued) (h' : encodeCompanion c' = issued) :
    c = c' :=
  encodeCompanion_injective hb hb' (h.trans h'.symm)



/-
  Ed25519 refinement — Oct 22, 2026, second pass.
  Spelling: Ed25519, Edwards 25519, EdDSA over Curve25519, for signing.
  Not X25519, which is key agreement on the same curve, not signing.
  Ed25519 itself is still NOT formalized here: this section names the
  intended oracle for the generic SigningOracle and reuses its
  soundness and monotone lemmas, plus refinement transitivity.
  No new crypto fact is proved, and no signature is created here.
-/

/-- The intended Ed25519 oracle: the generic signing oracle, named
    for its intended instantiation. -/
abbrev Ed25519Oracle := SigningOracle

/-- Ed25519 oracle soundness, as an instance of the generic lemma. -/
theorem ed25519_oracle_sound (o : Ed25519Oracle)
    (encode : Companion → List UInt8) (p : Policy)
    (signer : PublicKey) (cl : Claim) (sig : Signature)
    (h : decide o.verify encode p signer cl sig = true) :
    o.valid signer (encode cl.subject) sig ∧
    fresh (runChecks o.verify encode p signer cl sig) = true :=
  decide_oracle_sound o encode p signer cl sig h

/-- Ed25519 oracle refinement is monotone, as an instance of the
    generic lemma: acceptance under the refining oracle carries
    to acceptance under the refined-to oracle. -/
theorem ed25519_oracle_refines_decide {o₁ o₂ : Ed25519Oracle}
    (href : ∀ pk msg sig, o₁.verify pk msg sig = true →
      o₂.verify pk msg sig = true)
    (encode : Companion → List UInt8) (p : Policy)
    (signer : PublicKey) (cl : Claim) (sig : Signature)
    (h : decide o₁.verify encode p signer cl sig = true) :
    decide o₂.verify encode p signer cl sig = true :=
  oracle_refines_decide href encode p signer cl sig h

/-- Refinement is transitive, so monotone acceptance chains. -/
theorem oracle_refinement_trans {o₁ o₂ o₃ : SigningOracle}
    (h12 : ∀ pk msg sig, o₁.verify pk msg sig = true →
      o₂.verify pk msg sig = true)
    (h23 : ∀ pk msg sig, o₂.verify pk msg sig = true →
      o₃.verify pk msg sig = true) :
    ∀ pk msg sig, o₁.verify pk msg sig = true →
      o₃.verify pk msg sig = true :=
  fun pk msg sig h => h23 pk msg sig (h12 pk msg sig h)

/-- Ed25519 refinement transitivity, with monotone acceptance chained. -/
theorem ed25519_oracle_refinement_trans {o₁ o₂ o₃ : Ed25519Oracle}
    (h12 : ∀ pk msg sig, o₁.verify pk msg sig = true →
      o₂.verify pk msg sig = true)
    (h23 : ∀ pk msg sig, o₂.verify pk msg sig = true →
      o₃.verify pk msg sig = true)
    (encode : Companion → List UInt8) (p : Policy)
    (signer : PublicKey) (cl : Claim) (sig : Signature)
    (h : decide o₁.verify encode p signer cl sig = true) :
    decide o₃.verify encode p signer cl sig = true :=
  ed25519_oracle_refines_decide
    (oracle_refinement_trans h12 h23) encode p signer cl sig h

/--
  Ed448 refinement — Oct 24, 2026, gap close, model only.
  Spelling: Ed448, Edwards448, EdDSA over Curve448, for signing.
  Ed448 itself is still NOT formalized here: this section names the
  intended oracle for the generic SigningOracle and reuses its
  soundness and monotone lemmas, plus refinement transitivity.
  No new crypto fact is proved, and no signature is created here.
  Parameters, recorded, not formalized: p = 2^448 - 2^224 - 1,
  SHAKE256 inside, signature 114 bytes, distinct from Ed25519.
-/
abbrev Ed448Oracle := SigningOracle

/-- Ed448 oracle soundness, as an instance of the generic lemma. -/
theorem ed448_oracle_sound (o : Ed448Oracle)
    (encode : Companion → List UInt8) (p : Policy)
    (signer : PublicKey) (cl : Claim) (sig : Signature)
    (h : decide o.verify encode p signer cl sig = true) :
    o.valid signer (encode cl.subject) sig ∧
    fresh (runChecks o.verify encode p signer cl sig) = true :=
  decide_oracle_sound o encode p signer cl sig h

/-- Ed448 oracle refinement is monotone, as an instance of the
    generic lemma. -/
theorem ed448_oracle_refines_decide {o₁ o₂ : Ed448Oracle}
    (href : ∀ pk msg sig, o₁.verify pk msg sig = true →
      o₂.verify pk msg sig = true)
    (encode : Companion → List UInt8) (p : Policy)
    (signer : PublicKey) (cl : Claim) (sig : Signature)
    (h : decide o₁.verify encode p signer cl sig = true) :
    decide o₂.verify encode p signer cl sig = true :=
  oracle_refines_decide href encode p signer cl sig h


end NuminaAuth
