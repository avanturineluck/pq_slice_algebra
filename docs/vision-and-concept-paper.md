# A calculus of authenticated slices

## Vision and concept paper for `pq_slice_algebra`

**SPDX-License-Identifier: MIT-0**

### Abstract

A public key can authenticate an entire structure while a particular transaction needs evidence about only a small part of it. The central engineering problem is to determine what that evidence must contain, how its recipient reconstructs the authenticated structure, which properties of the underlying values survive reconstruction, and what the recipient is entitled to conclude.

Post-quantum signatures, multiparty custody, commitments to balances, selective disclosure and verifiable computation each give this problem a different form. They share enough mathematical structure to justify a common reference implementation. Their security arguments remain distinct.

The proposed foundation of `pq_slice_algebra` is a calculus of authenticated slices. A slice selects terminals of a coordinate-addressed tree, exposes the boundary necessary for reconstruction, and carries a bounded representation of the values being combined. The distinction between a prover's value and its wire representation permits the same reconstruction machinery to accommodate unweighted authentication, transparent accounting and opaque commitments.

Three ideas give the program its coherence. The first is a physical observation about SHA-256 framing that permits a useful amount of additional information in an existing leaf compression budget. The second is a structural theorem about mixed-height tree openings that applies independently of the hash function. The third is a separation between authenticating a representation and establishing the relation it represents.

The purpose of the executable reference is to make these ideas precise enough to reproduce, challenge, formalize and reuse. Its most durable contributions should be small mathematical statements with explicit hypotheses, encodings whose costs can be independently calculated, and examples that reveal precisely where one model ends and another begins.

This is a living document, revised together with the repository it describes, [avanturineluck/pq_slice_algebra](https://github.com/avanturineluck/pq_slice_algebra). Line numbers and line counts describe `pq_slice_algebra.py` in the same commit as this text. Measured figures name the revision at which they were taken.

## 1. The problem of composition

### 1.1 What classical linearity buys

A useful property of classical signature systems built around linear groups is that the representation of a public key participates directly in algebraic operations.

For a fixed generator \(G\), the map \(x\mapsto xG\) respects addition. A combination of secret scalars has a corresponding combination of public points. With the appropriate protocol, this structure supports joint signing, public key derivation, additive tweaks and compact proofs of relations between keys.

Act XIII uses SymPy to solve the scalar equation \(r+ex-s=0\). One transcript (\(q=1\)) leaves an affine line in the nonce and secret scalar. Two transcripts (\(q=2\)) sharing a nonce intersect at a unique solution when the challenges differ. The proof-sketch comment connects this calculation to the classical public-key map \(X=xG\). Its larger architectural significance is that several operations can share a compact public representation. The protocol designer can express a relationship between participants without exposing a separate authentication path for each participant.

Even in this setting, the algebra supplies only part of the design. Nonce management, participant identification, transcript construction, key registration and signing coordination have independent responsibilities. The linear equation alone does not specify a secure multiparty protocol.

A post-quantum design cannot assume that this particular public-key composition mechanism remains available. Hash-based signatures offer a different starting point. A hash can authenticate an ordered collection of values efficiently, yet hashing two public commitments supplies no general rule for calculating a commitment to the sum of their underlying values.

This changes the question. Instead of asking how every desired policy can be expressed as arithmetic on a public key, ask which portions of an authenticated structure a transaction needs to disclose and which additional relations it needs to establish.

### 1.2 Statefulness × wire size × verification and proving work

Hash-based signatures make three resources particularly visible.

|Resource|Engineering question|Costs easily overlooked|
|---|---|---|
|Statefulness|What information must survive between authorizations?|Durable allocation, concurrency, backup restoration, abandoned interactions, recovery and key lifetime|
|Wire size|What must travel with an authorization or opening?|Authentication paths, indices, domain information, commitments, proof coefficients and canonical framing|
|Verification and proving work|What must each participant compute?|Precomputation, memory traffic, signing variability, rejection paths, proof generation and verification|

The three-way trade-off is a design framework. A general impossibility theorem would require a model specifying the available primitives, state model, permitted interaction, security experiment and resource measures.

A stateful signature can assign a distinct one-time signing capability to each authorization. The current symbolic model derives compact stateful witnesses by exploiting this allocation. Its price includes the engineering needed to ensure that the allocation survives failures.

A stateless signature removes the need to maintain that particular sequence of consumable capabilities. It pays through a different construction, with associated signature and computation costs. State-independent signing also leaves ordinary requirements concerning key custody, randomness where applicable, message binding and implementation correctness intact.

A proof system can replace disclosure of a large collection of values with evidence that they satisfy a relation. This introduces a prover, a statement, a transcript, an arithmetic representation and a verification argument. A short commitment can coexist with a large opening.

These distinctions matter most in a system such as Bitcoin, where the party producing evidence, the party paying for transaction bytes, the parties retaining recovery material and the population verifying historical transactions can be different.

An attractive design should therefore describe a vector of costs before choosing an objective function. A decrease in average signing work cannot compensate silently for a larger worst-case verification obligation. A smaller public key says little about the cost of spending from it. A reduction in wire size deserves particular scrutiny when it transfers complexity into long-lived private state.

### 1.3 The role of SHRINCS

The SHRINCS constructions modeled in Acts I and IV–VI provide a concrete setting for this investigation.

The symbolic source distinguishes a stateful branch with WOTS+C and FXMSS from a stateless branch involving FORS and a hypertree. Its composite public key contains a seed and two roots. A stateful authentication path identifies its starting coordinate and supplies the siblings needed to reach the stateful root. The stateless branch has a separate representation and verification procedure.

This pairing suggests a practical systems objective. A wallet should be able to exploit compact authorization when its state is reliable and retain a separately understood means of recovery when the assumptions supporting that state cease to hold.

An actual wallet needs an explicit account of allocation, persistence, restoration, concurrent use and recovery authorization. A symbolic example that reconstructs both branches cannot settle those questions.

The executable reference can nevertheless contribute something fundamental. It can expose where the state assumptions enter the construction, which bytes select each branch, how a message binds to the public key, and how the work changes with the shape of the authentication path.

## 2. A physical boundary that motivates the algebra

### 2.1 Deriving the available space

The SHA-256 framing model in `CallFrame` and Act I starts with a 16-byte public seed followed by 48 zero bytes, filling one 64-byte block.

Where this entire first block is fixed and its compression state is reusable, an input of \(L\geq64\) bytes has an online compression count

\[
C_{\mathrm{online}}(L)=\left\lceil\frac{L+9}{64}\right\rceil-1=\left\lceil\frac{L-55}{64}\right\rceil.
\]

The nine bytes account for the minimum SHA-256 padding overhead. The ceiling accounts for any additional zero padding needed to complete the final block.

The modeled WOTS+C public-key compressor \(T_+\) contains the cached block, a 22-byte address and 32 chain tips of 16 bytes each.

\[
L_{T_+}=64+22+32\cdot16=598.
\]

Ten complete SHA-256 blocks accommodate 640 bytes. After the 598-byte input and minimum padding, the available space is

\[
640-598-9=33\text{ bytes}.
\]

Consequently,

\[
C_{\mathrm{online}}(598+B)=9\qquad\text{for }0\leq B\leq33.
\]

At \(B=34\), the online count becomes ten.

The distinction between 33 and 32 bytes deserves preservation. The former follows from the framing arithmetic. The latter is the design envelope chosen by `ChannelSpec`, `SlicePublicKey` and the selected opaque representations.

Thirty-two bytes admit several useful interpretations.

|Representation|Payload|
|---|---:|
|Unweighted terminal|0 bytes|
|Sixteen unsigned 16-bit channels|32 bytes|
|Four unsigned 64-bit channels|32 bytes|
|One opaque commitment|32 bytes|

This observation motivates the separation between a large private value and a small public representation. It gives the representation a concrete engineering budget.

The spare byte has no assigned universal meaning. Any future use would need an explicit encoding decision and a review of every frame affected by that decision.

### 2.2 The scope of the saving

The calculation concerns one leaf compressor under one midstate assumption.

For a modeled outer merge with digest width \(b\) and wire payload width \(B\) per child, the source uses an input length of

\[
L_{\mathrm{merge}}=64+22+2b+2B.
\]

The two children therefore have a different cost profile from the public-key compressor.

|Digest width|Wire payload per child|Modeled input|Online compressions|
|---:|---:|---:|---:|
|16 bytes|0 bytes|118 bytes|1|
|16 bytes|2 bytes|122 bytes|2|
|16 bytes|32 bytes|182 bytes|2|
|32 bytes|0 bytes|150 bytes|2|
|32 bytes|16 bytes|182 bytes|2|
|32 bytes|32 bytes|214 bytes|3|

The leaf can accept a 32-byte payload without another online compression while a path containing many internal merges becomes more expensive. A public key can grow. A frontier can carry additional fields. Opaque representations may require supplementary commitments along the reconstructed spine.

The appropriate claim is local and exact. Under the stated framing assumptions, the additional payload fits within the existing \(T_+\) compression count. The cost of the complete protocol remains a separate calculation.

### 2.3 Framing as a specification problem

Act I constructs 29 `CallFrame` descriptors spanning SHRINCS-oriented primitives and independent research extensions. It checks combinations of lengths, designated prefix classes, address types and subtags. It also examines selected tagged-hash prefixes.

This is a valuable intermediate representation. A reader can inspect why two calls have different roles and calculate their block boundaries.

A descriptor remains one level above a concrete encoding. Establishing correspondence with an implementation requires the actual byte sequence for each field, its width, the ordering of fields, permitted lengths, the location of discriminators and the handling of reserved values.

For example, the source models the grind invocation using a ten-byte address prefix. Its length is

\[
64+10+32+8+2=116,
\]

which fits within one online block. The analogous calculation with a full 22-byte address gives 128 bytes and two online blocks. The engineering question is whether the abbreviated address has exactly the specified interpretation in the intended protocol.

`H_rs_col_leaf` presents a different issue. Its descriptor is variable-length, while the illustrated compression count uses a particular nominal length. Bundling several field elements into one column changes the input length. A complete accounting needs the actual column width.

A framing concordance connects three independently inspectable objects.

1. The mathematical operation and its typed arguments.
2. The byte sequence supplied to the selected primitive.
3. The work charged by the relevant implementation or abstract machine.

The [SHRINCS framing concordance](https://github.com/avanturineluck/pq_slice_algebra/blob/main/docs/shrincs-concordance.md) records these connections for all 29 descriptors. It lists the two leading 16-byte fields, address type, length and block counts of each frame, and marks which frames correspond to BIP-363 and which are extensions developed here. Those classifications are inferred from the model, and the specification keeps its authority over the bytes.

Each connection should identify the revision and definition that give it authority. An unresolved correspondence is useful information for an implementer.

## 3. The two-sorted algebra

### 3.1 Values and representations

Write a conceptual fiber as

\[
\mathcal F=(V,\oplus,0_V,W,0_W,\tau_v),
\qquad
(V,\oplus,0_V)\xrightarrow{\ \tau_v\ }(W,0_W).
\]

Here \(V\) is the space in which a prover constructs or combines values. \(W\) is the space of representations required at the authentication boundary. The projection \(\tau_v\) supplies the representation of a value.

In the intended pointed interpretation,

\[
\tau_v(0_V)=0_W.
\]

The reason to keep the spaces separate is that addition of underlying values and reconstruction of authenticated representations can have very different implementations.

A transparent channel can carry the value itself. A codeword can have a large coefficient vector, an evaluation table and a column tree, with a single digest as its external representation. A collection of heterogeneous capabilities can have an entire hierarchy of such objects behind one root.

The Python protocol `FiberMonoid[V, W]` captures this distinction through `merge_fiber`, `project_wire`, `wire_term` and `resolve_parent_wire`, together with predicates for the zero element and wire validity.

The protocol is an interface. The name expresses an intended mathematical structure whose precise laws depend on the instance.

### 3.2 Which monoid laws actually hold?

Three levels of equality are useful.

- **Semantic equality** concerns the quantities or statements represented by a value.
- **Representation equality** concerns the exact carrier, including masks, coordinates and auxiliary data.
- **Wire equality** concerns the externally represented value or commitment.

A law concerning semantic equality need not hold for the two other forms of equality.

The unit instance is the simplest case. Its carrier and representation each contain the empty tuple. Its operation is total and its public projection is trivial.

Transparent unsigned channels are more subtle. Componentwise addition of natural numbers forms a commutative monoid. Restricting the components to a fixed unsigned width and rejecting overflow produces a checked partial operation.

For a component bounded by \(M\), the operation is defined when

\[
a+b\leq M.
\]

For nonnegative inputs whose total fits within \(M\), every intermediate subtotal also fits. Associativity of natural-number addition then gives agreement between valid parenthesizations. Beyond that domain, an implementation needs an explicit failure result.

This is a useful mathematical account of `TransparentChannelFiberMonoid`. Calling the bounded carrier an unrestricted monoid would conceal a condition that matters to accounting.

The codeword and capability instances require a different refinement. The source's merging functions accept a parent coordinate. Codeword construction can change masks and tree tags. The resulting private object may differ even when its represented slot vector is unchanged.

A promising formal model is to define a semantic interpretation \(\sigma\) and state an instance-specific law

\[
\sigma\bigl(\operatorname{merge}_{\ell,i}(v_L,v_R)\bigr)=\sigma(v_L)\oplus\sigma(v_R)
\]

whenever the inputs are admissible.

This formulation accommodates coordinate-dependent representations. It also makes room for an occupancy component where an active encoding of an all-zero vector must remain distinguishable from an absent branch.

The full carrier may be a representation of a monoid, a partial algebra, or a family of operations indexed by coordinates. The useful common contract is the explicit relationship between those operations and their intended semantics.

### 3.3 The sparse node operation

A node carries a digest and a wire representation. The symbolic model gives absence a distinct, out-of-band sentinel.

\[
\mathrm{Empty}=(\bot,0_W).
\]

An active node may contain an all-zero digest or a zero-valued payload. Such an object remains active.

The conceptual merge is written

\[
N_L\boxplus_{[\delta,\ell,i]}N_R.
\]

The coordinate \((\ell,i)\) identifies the parent. The domain \(\delta\) identifies the role of the tree. The principal research domains in the source are 18 for the outer FXMSS-related tree, 23 for the inner capability tree and 24 for codeword columns.

When both children are absent, the sparse operation returns absence without a hash. Otherwise it constructs an ordered parent and records the relevant child occupancy.

For an outer typed merge, the symbolic digest contains the seed, coordinate, wire shape, digest width, occupancy mask and both ordered child digest-representation pairs. The parent wire representation is resolved separately.

This separation has several consequences.

The value projection of a transparent addition can be commutative. The digest operation remains ordered. Interchanging children changes the authenticated structure even when it preserves the total.

Tree height and index also matter. Reusing an identical pair of child values at a different coordinate represents a different position in the tree.

An empty sibling is a structural fact. Giving it the same representation as an active zero-valued child would discard information needed to reconstruct the intended tree.

Finally, an opaque parent commitment can require evidence beyond the child digests. The common reconstruction machinery can transport and authenticate these commitments without knowing how their underlying values were combined.

### 3.4 Three related operations in the source

The current file contains several useful levels of description.

|Operation|Purpose|
|---|---|
|`BoxPlus`|An unevaluated symbolic expression supporting projection, substitution, display and algebraic examples|
|`merge_slice_nodes`|A typed outer merge with wire validation, checked parent resolution and explicit occupancy|
|`fxmss_climb`|An ordered authentication-path fold using the dedicated FXMSS compression term|

The internal capability and column trees also use their own compression terms.

These operations have structural correspondences. Byte-level equivalence requires additional work. For example, the dedicated `ℋ_fxmss` term and the generic `ℋ_merge` term have different argument structures. The unit fiber demonstrates that the generic reconstruction can operate with a zero-length payload. Establishing a particular SHRINCS encoding requires a separate refinement argument connecting the selected operations.

There is value in retaining both the concise symbolic notation and the typed implementation. Their relationship should be stated through explicit projections and agreement propositions. A reader should be able to tell which expressions are mathematical illustrations and which describe the intended protocol interface.

## 4. The geometry of a slice

### 4.1 Coordinates and mixed heights

Let a binary tree have maximum height \(D\). Represent a node by \((h,i)\), with \(h=0\) at the finest leaf level and the root at \((D,0)\).

The node represents the half-open interval

\[
I(h,i)=[i2^h,(i+1)2^h).
\]

A terminal at height \(h>0\) represents a region that the selected tree regards as indivisible. This convention permits unbalanced trees and trees containing terminals at different heights.

Two dyadic intervals are either disjoint or one contains the other. A set of terminals is prefix-free when no represented interval contains another selected interval.

A canonical ordering lists intervals from left to right. For consecutive terminals \(a,b\), the condition

\[
\operatorname{end}(I_a)\leq\operatorname{start}(I_b)
\]

establishes both ordering and disjointness. By transitivity, all selected intervals are pairwise disjoint.

`is_canonical_dfs_prefix_free` implements this check with additional coordinate bounds. The source limits the maximum height to 255 and normally caps terminal indices at 32 bits. These are profile choices. The elementary interval theorem needs neither numerical constant.

The general interval formulation is important for formalization. It avoids dependence on a particular list traversal, machine word size or Python container.

### 4.2 Spine, frontier and hidden interior

Let \(\mathcal S\) be a nonempty selection of active terminals in an admissible tree \(\mathcal T_{\mathcal A}\).

Define \(\mathcal P(\mathcal S)\) as the union of the selected terminals and their ancestor paths to the root.

For each non-root spine node, consider its sibling. If the sibling is outside the spine, include that sibling in the frontier \(\partial\mathcal S\).

The remaining nodes strictly beneath frontier roots form the hidden interior \(\mathcal U(\mathcal S)\).

With a tree universe that includes the required sibling positions and respects terminal boundaries, the result is

\[
\mathcal T_{\mathcal A}=\mathcal P(\mathcal S)\sqcup\partial\mathcal S\sqcup\mathcal U(\mathcal S).
\]

The distinction between the tree universe and the set of occupied nodes is essential. A structural frontier position may be empty. It is still a position about which the verifier needs an unambiguous answer.

The frontier is an antichain. If one frontier node were a proper ancestor of another, the latter's parent would lie below a subtree already excluded from the spine. That contradicts the definition of a frontier node as a sibling of a spine node.

Every node outside the spine is reached through exactly one first departure from it. This identifies a unique frontier ancestor and establishes the decomposition.

### 4.3 A counting identity

Consider the finite tree formed by the spine and its frontier. Every internal vertex has exactly two children. Its leaves are the selected terminals and the frontier positions.

Write

\[
s=|\mathcal S|,\qquad p=|\mathcal P(\mathcal S)|,\qquad f=|\partial\mathcal S|.
\]

There are \(p-s\) internal vertices and \(s+f\) leaves.

A finite full binary tree has one more leaf than internal vertices. Therefore

\[
s+f=p-s+1,
\]

and hence

\[
\boxed{f=p-2s+1.}
\]

The number of necessary parent reconstructions is

\[
m=p-s=s+f-1.
\]

This identity applies to mixed-height selections. It distinguishes three quantities that a proof-size model can easily conflate.

- The number of selected terminals.
- The number of structural frontier positions.
- The number of parent operations.

A fourth quantity, the number of transmitted frontier nodes, depends on occupancy and the encoding of absence.

### 4.4 A complete small example

The mixed-height example in Act III uses a tree of height three and selects

\[
\mathcal S=\{(0,0),(1,2),(0,6)\}.
\]

Their intervals are \([0,1)\), \([4,6)\) and \([6,7)\). The last two meet at a boundary without overlapping.

|Height|Spine positions|Frontier positions|
|---:|---|---|
|0|`(0,0)`, `(0,6)`|`(0,1)`, `(0,7)`|
|1|`(1,0)`, `(1,2)`, `(1,3)`|`(1,1)`|
|2|`(2,0)`, `(2,1)`|None|
|3|`(3,0)`|None|

Here \(s=3\), \(p=8\), \(f=3\) and \(m=5\).

The example supplies active frontier nodes at `(0,1)` and `(1,1)`. It omits `(0,7)`, which the sparse reconstruction interprets as empty.

The parent operations occur at `(1,0)`, `(1,3)`, `(2,0)`, `(2,1)` and `(3,0)`. The terminal `(1,2)` already supplies its representation and needs no reconstruction beneath it.

The example therefore contains three selected terminals, three frontier positions, two transmitted frontier nodes and five parent operations.

A deterministic reference vector can express the tree, terminal ordering, occupancy, parent orientations and expected root independently. No cryptographic assumption is needed to verify the geometry.

### 4.5 From a cut to the root

`climb_slice` implements the following general construction.

1. Validate the depth and the nonempty, ordered, prefix-free selection.
2. Check that the selected coordinates agree with the supplied terminal map.
3. Construct the spine and expected frontier.
4. Reject extraneous frontier positions and explicitly supplied empty nodes.
5. Supply the designated empty value for omitted frontier positions.
6. Reconstruct the missing spine nodes in increasing height order.
7. Return the resulting root and the reconstruction data.

A correctness theorem can be stated independently of the hash implementation.

Let \(T\) be a well-formed reference tree whose nodes are constructed by a deterministic, coordinate-indexed operation. Supply the values of the selected terminals and exactly the occupied frontier nodes of \(T\). Assume omitted frontier positions denote the declared empty value and every required merge succeeds. Every merge must be admissible, including all non-overflow checks. For opaque fibers such as `CosetCodewordFiber` and `SheafSliceMonoid`, supply authentic internal parent commitments in `spine_hints` at exactly the active internal spine coordinates. The child commitments alone do not determine those parent representations.

Then the reconstructed value at every spine coordinate equals the value at that coordinate in \(T\).

The proof is induction on height. The selected terminals and frontier supply the base values. Each remaining spine coordinate has two children whose values agree by the induction hypothesis or by the supplied cut. Determinism of the same ordered merge gives equality at the parent.

The Lean theorem `reconstructFromBoundary_eq_evalSubtree` proves this agreement for a common merge function over natural-number coordinates. Section 12 describes its hypotheses and what they leave out.

This theorem establishes agreement with construction. Comparing the reconstructed root with an independently supplied public root is a further step, and the security meaning of that equality belongs to the selected commitment scheme.

### 4.6 A structural bound for dense multiproofs

For a complete binary tree of depth \(D\) with \(t\) distinct finest-level leaves selected, let \(a_h\) count their distinct ancestors at height \(h\).

Then

\[
a_h\leq\min(t,2^{D-h}),
\]

and

\[
f=\sum_{h=0}^{D}a_h-2t+1.
\]

These relations distinguish the influence of query placement from the influence of field width or hash choice.

Consider a binary illustration with \(D=24\) and \(t=128\). If the selected leaves form one aligned complete subtree, the frontier contains 17 positions. If there is one selected leaf in each of the 128 subtrees at depth seven from the root, the frontier contains 2,176 positions.

The first count follows by climbing from the complete selected subtree through the remaining 17 levels. For the second, the occupied spine contains

\[
(1+2+\cdots+64)+18\cdot128=2431
\]

vertices, giving \(2431-256+1=2176\) frontier positions.

These are structural counts for the specified binary representation. They illustrate why an average frontier length cannot establish a universal opening-size bound. A benchmark permitting other arities or representations requires its own argument.

## 5. What the common interface unifies

### 5.1 The unit fiber

`UnitFiberMonoid` uses the empty tuple for its carrier and wire representation. Its wire width is zero.

This is an important instance because it asks whether the common structure remains useful after removing the accounting payload. The answer is affirmative for coordinate validation, occupancy, deterministic reconstruction and root comparison.

The resulting public-key model can have 48 bytes, comprising the modeled 16-byte seed and two 16-byte roots.

The unit fiber provides a reference point for understanding additional representations. It avoids making weighted channels or polynomial arithmetic prerequisites for ordinary authenticated-tree reasoning.

### 5.2 Transparent quorum and reserve channels

`TransparentChannelFiberMonoid` projects a vector directly onto the wire.

For admissible vectors,

\[
\tau_v(v_L\oplus v_R)=\tau_v(v_L)+\tau_v(v_R).
\]

The verifier can calculate the parent representation from its children. The source rejects concrete unsigned overflow and distinguishes concrete integer inputs from symbolic values.

For a reconstructed tree with nonnegative, non-wrapping channels, the cut gives a conservation law

\[
V_{\mathrm{root}}=V_{\mathrm{sign}}+V_{\mathrm{tweak}}+V_{\mathrm{frontier}}.
\]

The equation follows by repeatedly substituting the child sums at reconstructed parents. It expresses an accounting fact about the represented tree.

A voting policy can then interpret a positive channel as participation. Two authenticated leaves assigned to one participant may contribute two units to the value vector while producing a single participation indicator. The source demonstrates this distinction with a WOTS+C terminal and a stateless anchor assigned to the same party.

For reserve accounting, the meaning changes. The value represents a quantity whose magnitude matters. Converting a positive balance to an indicator would destroy the intended information.

The same carrier operation therefore supports distinct policy interpretations. Those interpretations need separate definitions, including the origin of channel assignments, permissible weights, the treatment of recovery leaves and the meaning of the committed total.

A reserve commitment by itself also leaves external questions concerning asset ownership, liability completeness and the time of observation unresolved.

### 5.3 Detached witnesses and recovery

The outer witness model contains three terminal kinds.

|Witness|Role|
|---|---|
|`WotsWitness`|A stateful authorization represented through symbolic chain recovery|
|`SlAnchorWitness`|A stateless recovery authorization bound to a designated coordinate|
|`TweakWitness`|A disclosed payload and salt interpreted by an application policy|

The signed message construction includes public-key material, context and message. Individual signer helpers depend on the signer's own coordinate and witness data. They do not require a complete list of peer openings.

This permits a useful separation between producing an individual authorization and assembling a particular proof of policy satisfaction. Act VII illustrates different combinations of participants using a common public tree.

The model also places a stateless recovery terminal within an existing party subtree. Reserving an existing terminal position can avoid another level on the ordinary path. The cost includes the loss of that position for ordinary use and the separate recovery witness.

Several systems questions remain outside the algebra. An implementation needs a durable rule for authorizing and recording use of a stateful terminal. It needs to distinguish reproduction of an existing authorization from authorization of a new message. It needs a policy for interrupted signing, concurrent requests and recovery from stale backups.

The symbolic reuse of one witness across different assemblies is evidence about the witness dependency graph. A claim about leaves consumed under every possible wallet failure requires a wallet state model.

### 5.4 Watch-only derivation and policy

Act VIII models an invoice commitment constructed from a policy branch, an authorization branch and a payload-bearing tweak terminal.

An important distinction is whether disclosure of the payload is part of the intended authorization condition.

A zero-weight tweak can contribute to the public root while an authorization uses a frontier representation in place of its disclosure. A policy that requires disclosure needs an explicit condition expressing that requirement. The source demonstrates a dedicated nonzero channel for this purpose.

The crown example is especially instructive. It compares the aggregate frontier value with the value of a designated policy subtree. Under nonnegative transparent arithmetic, equality means that the remaining frontier contributes zero in the compared channels.

That conclusion depends on the interpretation of zero, the admissibility of the channels and the status of the designated subtree. Both paths take the occupancy condition from Layer 1, and each compares the values in its own representation. A common application specification should settle the intended predicate and then establish agreement of its implementations.

In `verify_transparent_slice`, `crown_fast_path` (lines 1348–1352) uses the Layer-1 result `left_policy_in_frontier` (line 1302) and compares the aggregate frontier value with the wire value of the policy subtree. Layer 1 checks both that `left_pol` lies on the structural frontier and that the reconstructed node there is occupied. An omitted empty node would otherwise match a frontier that contributes nothing. An occupied policy subtree of weight zero still qualifies. The plaintext-codeword verifier uses the same presence check.

Watch-only derivation likewise concerns a particular allocation of information. The absence of a signing key from a derivation function is a useful structural property. The confidentiality of its other inputs, the linkability of its outputs and the authority represented by an invoice require independent definitions.

### 5.5 Capability trees

`SheafSliceMonoid` combines a family of capabilities indexed by positions in an inner tree.

A capability may represent policy values, a split, a balance, an encapsulation-related object or a more general arithmetic relation. Each capability has a local carrier and projects to a commitment. The inner tree combines these commitments into a single root \(\mathcal M_u\).

The outer representation can therefore remain 32 bytes while the set of represented capabilities grows.

This is an economical interface for selective disclosure. A verifier interested in a particular capability can receive its root and the corresponding inner frontier. Other capability roots may remain represented by authenticated subtrees.

The implementation bounds `cap_depth` between one and eight, supporting up to 256 positions. Its depth-three example combines capabilities at positions 0, 2 and 6 with differing slot counts and field geometries.

The term *sheaf* describes the intended ability to assemble and selectively inspect related local data. The implementation supplies an indexed family of fibers, a product-like merge and an authenticated tree of their projections. A mathematical sheaf interpretation would additionally need a specified underlying space, restriction maps and compatibility and gluing statements. Such a development should earn its place by simplifying an actual composition problem.

One fixed-size root also leaves the cost of each opening intact. The verifier still needs the applicable inner frontier and whatever evidence establishes the capability's content.

### 5.6 Codeword fibers

In `CosetCodewordFiber`, a private value contains a polynomial together with a column commitment and associated representation data.

Let \(\kappa_n\) be a multiplicative coset with vanishing polynomial \(Z_{\kappa_n}\). Given an interpolation polynomial \(P\) carrying the selected slot values, the represented polynomial has the form

\[
\widehat P(X)=P(X)+Z_{\kappa_n}(X)R(X).
\]

For every \(x\in\kappa_n\),

\[
\widehat P(x)=P(x).
\]

This exact identity supplies the semantic interpretation of a codeword fiber. The slot values survive a change of representation by a multiple of the vanishing polynomial.

When two active codewords are merged, the modeled carrier operation adds their polynomials. A one-sided merge can additionally introduce a fresh multiple of the vanishing polynomial. The slot interpretation still agrees with addition of the underlying values.

The wire projection is the root of a column tree. The representation is opaque to the outer verifier. It cannot calculate the parent root by adding the child roots.

This is precisely where the two-sorted interface is useful. It permits the carrier to retain its rich arithmetic structure while the outer authentication protocol handles a fixed-size commitment.

The interface also makes the remaining obligation visible. Another argument must establish the relationship between the committed child and parent values.

## 6. The boundary between authentication and proof

### 6.1 What Layer 1 establishes

`verify_slice_layer1` checks the public-key shape, witness kinds, coordinate ordering, wire validity and required terminal participation. It reconstructs the outer tree and compares both the computed root digest and its root commitment with the supplied public key.

For homomorphic representations, the parent wire values are calculated. The expected set of supplementary spine hints is empty.

For opaque representations, the parent wire values are supplied at the active internal spine coordinates. The verifier checks the exact domain of these hints.

The resulting evidence includes reconstructed nodes, the frontier, the signer and tweak coordinates and the child-parent relationships traversed during reconstruction.

This is an appropriate interface between authentication and higher-order verification. The higher layer can receive the actual reconstructed coordinates and commitments without reconstructing an unrelated view of the transaction.

A successful outer result establishes the consistency of the represented authentication structure under its modeled operations. A claim about balances, polynomial degrees, capability equivalence or ciphertext formation requires the appropriate additional relation.

### 6.2 Ownership of the public statement

Every verification interface should identify where its expected values originate.

`verify_column_multiproof` (lines 2295–2337) reconstructs a digest and compares it with `mp.code_root`, which is the prover's own claim. Its optional argument `expected_root` also binds the opening to a commitment that the caller has authenticated separately. A caller that omits the argument must compare `mp.code_root` itself, as the native verifier does when it checks committed column roots against a mapping of expected roots.

The distinction generalizes. A complete application statement can involve a public key, an authenticated outer coordinate, a capability index, a field geometry, an expected code root, a relation and its public inputs.

The architecture should make the path connecting these values inspectable. A useful specification would state how a verified outer opening determines a capability commitment and how that commitment determines the expected root for the arithmetic statement.

The current interfaces illustrate several ways to construct these relationships. The plaintext policy verifier receives a Layer-1 result and uses its reconstructed commitments. The native proof verifier receives an expected-root mapping and optionally receives sheaf verification inputs and capability bindings. These are related interfaces with different preconditions.

An application can make their composition clearer by deriving the relevant public statement from authenticated inputs and passing it through the verification layers as one coherent value.

This is an engineering responsibility even when each individual component has a strong formal correctness theorem.

`verify_native_coset` shows how much of this a verifier can check for its caller. The arguments `sheaf` and `expected_sheaf_roots` belong together, and supplying only one of them makes the function return `False` (lines 3857–3858). When both are present, every capability opening in the proof is checked against its expected sheaf root (lines 3859–3865). Column proofs are checked separately against `expected_roots` (lines 3895–3900).

The optional mapping `expected_cap_bindings` connects the two checks (lines 3866–3874). It assigns a committed identifier `cid` a coordinate and a capability index `cap_id`, and the function refuses unless `expected_roots[cid]` equals the root opened for that capability at that coordinate. Bindings supplied without the sheaf inputs are refused as well. A focused test keeps the capability opening fixed and supplies a valid proof about another codeword. The composed decision accepts that pair without the binding and refuses it with the binding.

A caller can require bindings for selected committed identifiers with `required_bound_ids` or for every committed identifier with `require_all_committed_bound` (lines 3849–3856). The verifier rejects unknown identifiers and missing required bindings. Other identifiers omitted from the mapping stay unbound. When the caller supplies neither sheaf argument, `verify_native_coset` rejects nonempty `proof.cap_openings` by default (lines 3847–3848). A caller that sets `allow_unchecked_cap_openings=True` accepts responsibility for checking those openings separately.

### 6.3 Three cryptographic models

The source brings together three families of reasoning.

|Family|Principal mathematical objects|What structural reasoning can establish|Additional assurance required|
|---|---|---|---|
|Hash-based authentication, Acts I–VIII|Typed frames, chains, ordered trees, paths and symbolic message terms|Lengths, deterministic reconstruction, dependency relationships and selected identities|Concrete encoding correspondence, applicable hash assumptions, signature security and state management|
|Coset proofs, Acts IX–X|Fields, polynomial identities, committed evaluations, challenges and arithmetic constraints|Slot preservation, divisibility, adjoint identities and agreement of represented relations|Commitment and transcript specifications, proof-system completeness and soundness, and any claimed privacy property|
|Encapsulation and combined statements, Acts XI–XII|Ring elements, coefficient vectors, signed encodings, public shares and ciphertext relations|Representation round trips, arithmetic consistency and conditional decoding correctness|A specified encapsulation protocol, distributions, share-management assumptions and its security argument|

The shared tree machinery transports evidence between these families. It cannot transfer a security theorem from one family to another.

In particular, the source associates different digest widths with different intended security roles, including enhanced target collision resistance and collision resistance. The widths are meaningful inputs to a framing calculation. A security claim requires the applicable experiment, the role of the key, the permitted queries and the corresponding reduction.

Likewise, an extension field's cardinality is an exact arithmetic quantity. It does not by itself establish the soundness of every protocol using challenges from that field.

The reference should preserve these distinctions even when presenting an integrated example.

## 7. A separate chapter for arithmetic evidence

### 7.1 Base-field witnesses and extension-field challenges

`TowerFieldSpec` represents an extension

\[
\mathbb E=\mathbb F_p[\xi]/(I(\xi))
\]

through \(d\) base-field coordinates. Committed witness cells can remain in the base field while selected challenges and folded polynomials use the extension.

For a valid degree-\(d\) field extension, the cardinality is \(p^d\), and a coordinate representation using \(b\) bytes per base element requires \(db\) bytes per extension element before any alternative packing.

This arrangement permits independent reasoning about the representation of witnesses and the representation of challenges.

The mathematical premises include the base field, irreducibility of the extension polynomial, the interpretation of coordinates and the selected embedding. The Python examples include irreducibility checks for extension polynomials and concrete arithmetic identities. A reusable formalization should state all field hypotheses explicitly.

### 7.2 Nested cosets

Let \(\Omega\) be a multiplicative subgroup of size \(N\), with generator \(\omega\). Choose a nonzero shift \(c\) such that the selected slot cosets are disjoint from the evaluation domain.

For \(n\mid N\), define

\[
\kappa_n=c\langle\omega^{N/n}\rangle,
\qquad
Z_n(X)=X^n-c^n.
\]

If \(n_1\mid n_2\), the same shift gives a natural inclusion

\[
\kappa_{n_1}\subseteq\kappa_{n_2}
\]

and the polynomial divisibility relation

\[
Z_{n_1}(X)\mid Z_{n_2}(X).
\]

The inclusion identifies the smaller set of slots with a fixed stride in the larger set. The source illustrates this with slot counts 16, 64 and 1,024.

These properties provide a useful basis for expressing relations between capabilities that need different numbers of slots. They also suggest small formalization targets independent of the surrounding proof system.

The admissibility conditions deserve explicit treatment. A multiplicative coset requires a nonzero shift. A slot map requires distinct points and a declared ordering. Arithmetic requiring division needs the relevant denominators to be invertible. A size parameter alone does not express these conditions.

`CosetGeometry.__post_init__` checks the first of these conditions directly. It requires `c_shift % p != 0` (line 2122) beside the test that the shifted domain is disjoint from the evaluation domain (line 2123). The disjointness test alone would accept a zero shift, because \(0^N\neq1\) for positive \(N\), while multiplication by zero collapses the entire domain to one point. With a nonzero shift, the coset cardinality argument applies to a geometry supplied by a caller as well as to those defined in the source. Both checks are `assert` statements, so they apply only when the interpreter runs without optimization.

### 7.3 The constant-term identity

For a multiplicative coset of size \(n\), the precise power-sum identity for nonnegative integers \(k\) is

\[
\sum_{x\in\kappa_n}x^k=
\begin{cases}
n c^k & n\mid k,\\
0 & n\nmid k.
\end{cases}
\]

The shift factor matters when the exponent is a positive multiple of \(n\).

The explanatory sketch of Act IX states the identity with this factor (line 5914), and a focused test checks it on a shifted coset of four points. The constant-term argument also has a particularly clean formulation in which the factor does not appear.

For a polynomial \(R(X)\) of degree strictly below \(n\),

\[
\sum_{x\in\kappa_n}R(x)=nR(0).
\]

Indeed, only its constant term survives the sum.

Consequently, if \(F\) has slot sum \(T\), division by \(Z_n\) gives a remainder with constant coefficient \(T/n\), assuming \(n\) is invertible in the field. The remaining terms of the remainder are divisible by \(X\).

Thus

\[
F(X)=T/n+XG(X)+Z_n(X)Q(X).
\]

This is an exact polynomial statement. It is a useful example of why a foundational reference should show the derivation and its hypotheses alongside the executable check.

### 7.4 Linear constraints and adjoints

The arithmetic engine describes linear requirements through operators whose adjoints accumulate contributions into witness slots.

For a linear map \(L\), the basic identity is

\[
\langle r,Lw\rangle=\langle L^\mathsf{T}r,w\rangle.
\]

It permits the representation of a collection of linear relations through their action on challenges. The source uses this structure for limb reconstruction, conservation, quorum margins, cross-capability equality, sparse arithmetic equations and encapsulation-related arithmetic.

A useful reference interface should make the original relation \(Lw=b\) independently understandable. The adjoint implementation can then be checked against that relation.

The alternative of materializing a complete matrix is attractive for small examples because the intended statement is explicit. The matrix-free representation is more suitable for structured and larger instances. Both have a place. A small explicit example can serve as an independent specification of an optimized adjoint.

The same principle applies to quadratic constraints. The source's `QuadraticGate` carries both a polynomial function and an evaluation function. A consistency theorem can state that evaluating the polynomial construction agrees with the pointwise interpretation under the declared input conditions.

### 7.5 One witness tree and virtual quotients

`NativeCosetProofWire` groups capability openings, multiproofs for committed codewords, a witness multiproof, extension-polynomial coefficients, query positions, a nonce and transcript terms.

The principal organizational idea is to place the witness data and auxiliary coordinate polynomials in a common column tree. Several quotient values are represented through expressions evaluated at the queried points.

The phrase *one tree* refers to the bundled witness tree. An instance with previously committed codewords can still contain several additional column multiproofs. The complete proof may also require outer and capability-tree evidence.

This distinction is important for both architecture and cost.

The algebraic decomposition explains why several relation families can share a proof representation. The complete proof-system claim depends on a precise specification of the public statement, degree bounds, commitment semantics, transcript ordering, challenge distribution and verification experiment.

The Python file contains formulas for a Reed–Solomon rate, a unique-decoding-based proximity estimate and a grinding contribution. Its selected parameter checks exercise those formulas. A machine-checked proof of a protocol bound would additionally need to justify the applicability of the model and the composition of its assumptions and error terms.

The research program should keep the algebraic identities independently useful even while the proof-system argument remains open.

### 7.6 Integer semantics over fields

The reserve examples expose another important distinction. An equality in \(\mathbb F_p\) has a different meaning from an equality of unsigned monetary amounts.

A 64-bit unsigned value has the decomposition

\[
v=\sum_{j=0}^{3}2^{16j}v_j,\qquad 0\leq v_j<2^{16}.
\]

A conservation statement over several balances can use limb equations with explicit carries and endpoint conditions. Its interpretation depends on range constraints for each limb and carry, the number of terms in each equation and a bound sufficient to justify lifting the field equations to integer equations.

Act IX constructs a three-value example whose total is \(2{,}100{,}000{,}000{,}000{,}000\) satoshis. The source represents the values through four 16-bit limbs and supplies explicit carry witnesses.

The reusable concept is a refinement from field arithmetic to a declared integer domain. A successful example at a particular total and arity is valuable evidence for that example. The general theorem needs quantified bounds.

The same caution applies to the wider-field examples in Act X. A prime represented in 64 bits may still be smaller than \(2^{64}\). The representation of an unrestricted unsigned 64-bit value and the representation of one field element require an explicit correspondence.

### 7.7 Policy indicators

The source represents a quorum indicator through three degree-two equations.

\[
M(M-1)=0,\qquad (1-M)P=0,\qquad PI-M=0.
\]

Over a field, these equations imply that \(M=0\) when \(P=0\) and \(M=1\) when \(P\neq0\).

Multiplying \((1-M)P=0\) by \(I\) and substituting \(PI=M\) gives \((1-M)M=0\). Thus the Boolean equation is redundant over a field. The same derivation works in a commutative ring, where an idempotent can take values beyond zero and one. Keeping the equation makes the intended bit constraint visible.

For the intended voting interpretation, \(P\) represents a nonnegative participation count. Establishing that nonzero field membership agrees with positive integer participation requires a range and representation argument.

This distinction is a useful recurring pattern. A concise arithmetic relation may implement a clear application-level idea, provided the refinement between the two meanings is stated.

## 8. Encapsulation as an independently specified application

The encapsulation examples exercise an ambitious use of capability composition.

The source represents coefficient vectors in a negacyclic ring, supplies Module-LWE and Ring-LWE profiles, builds public shares, combines capabilities, expresses ciphertext-related equations and demonstrates conditional decoding with smudged partial shares.

Its reusable engineering contributions include the following.

- A distinction between ring coefficients and polynomial evaluations used to commit those coefficients.
- Explicit signed two's-complement decomposition and modular recomposition.
- A declared convention for matrix orientation.
- A structured linear operator with an adjoint interpretation.
- A cross-capability relation connecting an arithmetic witness to a represented message.
- An example connecting a watch-only invoice, an outer commitment and a proof-bearing object.

These are substantial representation and functional-correctness questions.

The meaning of *threshold* requires additional precision. `combine_mlwe_threshold_decapsulation` sums the supplied shares. The worked examples include aggregation across a specified group of parties. A general \(t\)-of-\(n\) service would require a definition of authorized subsets, share generation, participant identity, reconstruction, incomplete participation and the handling of invalid or repeated shares.

Similarly, the decoding margin is a conditional calculation about bounded arithmetic inputs. A complete correctness theorem would identify exactly how its input bounds follow from the protocol's generation and validation procedures.

The symbolic source uses a proof-verification condition before producing a partial decapsulation result. The intended relationship between the public statement being checked, the ciphertext being processed and the surrounding application should be explicit in any concrete specification.

`cca_guarded_mlwe_partial_decapsulate` (lines 4029–4052) states part of that relationship in code. It first collects every `ModuleLweEncapOp` of `spec` and returns `None` if there is none, or if any of them holds a ciphertext different from the argument `ct` (lines 4047–4049). It then verifies the proof against `spec`, and only after both checks does it pass `ct.p_B` to `smudged_mlwe_partial_decrypt`. The decision therefore covers the actual decryption input.

Act XII checks that the guard refuses when `spec` and `ct` both carry an altered ciphertext. A focused test covers two complementary cases. In the first, a genuine `spec` and proof accompany a different ciphertext. In the second, the proof verifies but its `spec` contains no encapsulation relation. The guard returns `None` in both.

The public matrix and public share enter through `spec`, and the committed roots enter through `expected_roots`. The guard calls `verify_native_coset` without sheaf arguments and inherits its default rejection of nonempty `proof.cap_openings` (lines 4050–4051). When the proof carries no capability openings, the caller must separately link any independently opened capability to the corresponding entry in `expected_roots`.

The resulting architecture should make the distinction between an arithmetic demonstration and an encapsulation protocol visible at its public interface. Names referring to chosen-ciphertext security, standardized algorithms or security categories express substantial additional obligations. They require their own documented definitions and evidence.

`pq_slice_algebra` can support that work through typed representations, deterministic arithmetic examples and independently stated correctness properties. It can do so without making an encapsulation security claim a prerequisite for the rest of the reference.

## 9. What the executable laws can establish

### 9.1 A hierarchy of evidence

The source is unusually valuable because it attempts to keep explanation and executable mathematics together. Preserving that value requires precision about the status of its claims.

|Evidence|What it supports|Illustration|
|---|---|---|
|Derived identity|A conclusion following from stated mathematical premises|The 33-byte padding calculation or the frontier counting identity|
|Source definition|The behavior expressed by a particular implementation|The accepted channel widths or the fields of `ColumnMultiproof`|
|Embedded assertion|An intended check for specified inputs|The three UXMSS authentication examples|
|Reproduced example|Observed behavior of identified code in an identified environment|A successful execution with the exact dependency versions recorded|
|Parameterized model|A quantity conditional on supplied dimensions or assumptions|The wire estimate using `avg_col_frontier_hashes`|
|Measured result|An observation from a described implementation and measurement method|Serialized byte length or elapsed prover time|
|Formal theorem|The proposition checked under its definitions and hypotheses|Reconstruction agreement for an explicitly defined tree, proved in Lean|
|Accepted benchmark evidence|Satisfaction of a particular external contract by the submitted artifacts|An accepted certificate and the associated benchmark result|

Movement between these categories requires evidence appropriate to the new claim.

A displayed SymPy equation constructed with `evaluate=False` is a presentation of a relationship. A successful finite assertion is evidence concerning the values it checks. A theorem quantified over all valid trees has a different scope.

The reference should make these distinctions easy to see in the narrative, in the names of examples and in generated summaries.

The 7,683-line `pq_slice_algebra.py` verifies 80 executable laws when the optional reference bridge reports `standalone` or `absent`. The count is 82 when the bridge reports `exercised`, because the live comparison adds two laws. A measured run at revision `5eac1583` also audited 846 names for glyph discipline, 36 fixed-arity primitives and 2 production soundness floors. Its environment was Python 3.15.2 with `sympy==1.14.0` and `mypy==2.5.0`, and execution with `-W error` produced zero warnings.

Three other bodies of evidence stand beside the executable. The Lean 4 (`v4.33.1`) library contains 36 public theorems. The three concordance documents, `docs/*-concordance.md`, relate the model to external contracts at pinned revisions. The focused tests in `tests/` recompute derived entries of those documents and exercise behavior that an ordinary run of the reference does not reach. Each of these supports its own kind of claim, and Section 10.3 describes how they divide the work.

### 9.2 Symbolic exposure analysis

The source's Dolev–Yao-style analysis treats designated cryptographic terms as opaque and collects selected exposed expressions. Its linear analysis projects out nuisance variables and studies the resulting row space over the rationals or a declared prime field.

Within a specified linear observation model, the distinction between individual recoverability and the rank of the observable subspace is important. A collection of observations can disclose a linear relationship without determining an individual coordinate.

The interpretation depends on several choices.

- Which objects expose terms and which fields they expose.
- Which operations are treated as opaque.
- Which quantities are modeled as unknowns.
- Which expressions qualify for linear analysis.
- Which coefficient domain is used.
- Which observations are included together.

The source's symbolic snapshots illustrate this dependence. A rank result is conditional on the selected expressions and abstraction.

A general confidentiality claim would additionally need a distributional model, a definition of the observer's information and a suitable security argument. The same applies to statements about unlinkability, hiding and zero knowledge.

The exposure analysis remains useful as a way to ask a precise, limited question about a representation. Its output should identify that question.

### 9.3 Exact formulas and modeled sizes

The stateful signature model in Act V gives a particularly clear derivation. For path length \(\Delta\),

\[
S_{\mathrm{SF}}(\Delta)=1+16+\left\lceil\frac{\min(\Delta,32)}8\right\rceil+2+32\cdot16+16\Delta.
\]

Under its cached-midstate and message assumptions, the model gives

\[
C_{\mathrm{SF}}(\Delta)=254+\Delta.
\]

At the two endpoint depths, the expressions give the following quantities.

|Path length|Modeled bytes|Modeled compressions|
|---:|---:|---:|
|1|548|255|
|255|4,615|509|

These calculations are exact evaluations of the stated formulas. Their correspondence to a particular implementation depends on its framing and work accounting.

The transparent slice model adds witness headers, a frontier occupancy bitmap and explicit frontier nodes. In the illustrated three-channel profile, the payload width is six bytes. Two depth-13 WOTS+C witnesses, 22 frontier positions and 21 occupied frontier nodes give

\[
(3+\lceil22/8\rceil)+2(2+6+2+16+2+512)+21(16+6)=1548\text{ bytes}.
\]

This is a useful example of a count whose component assumptions can be checked directly.

`native_coset_wire_bytes` has a different evidentiary status. It receives the number of frontier hashes per multiproof as a supplied parameter and uses maximum coefficient dimensions in several components. The parameter is named `avg_col_frontier_hashes`, but no measured or derived average stands behind the values used in the source.

Let \(t\) be the number of queries, \(b\) the base-field width, \(e\) the extension-field width, \(d_h\) the digest width, \(m\) the number of committed codewords, \(w\) the number of witness polynomials and \(a\) the supplied frontier-hash count.

The modeled opening components include

\[
B_{\mathrm{nodes}}=m(tb+ad_h)
\]

and

\[
B_{\mathrm{witness}}=t(wb+2e)+ad_h.
\]

The source's three illustrative totals are conditional on their supplied parameters.

|Example|Supplied frontier hashes per multiproof|Modeled total|
|---|---:|---:|
|Single-node Goldilocks reserve example|495|45,364 bytes|
|Three-node Goldilocks reserve example|495|81,684 bytes|
|Ring-based encapsulation bundle|678|70,476 bytes|

Section 4.6 gives \(f_{\max}(11,145)=4\cdot145+255-290+1=546\) for the Goldilocks geometry. Moving from 495 to 546 hashes adds 51 hashes or 1,632 bytes per multiproof. The single-node model has two multiproofs and reaches **48,628 bytes**. The three-node model has four and reaches **88,212 bytes**. For encapsulation, \(f_{\max}(13,132)=6\cdot132+255-264+1=784\). Moving from 678 to 784 adds 106 hashes or 3,392 bytes to the single witness multiproof, giving **73,868 bytes**. These ceilings hold with the other modeled components fixed.

`spec_gold_1`, `spec_gold_3` and `spec_cat1_prod` are sizing-only inputs to `native_coset_wire_bytes`. The executable computes their sizes without running the prover or verifier on those specifications. `spec_gold_3` contains three `LimbCarryRangeOp` checks, each with one 64-bit limb, and zero conservation or spine-merge constraints. The Goldilocks modulus \(p=2^{64}-2^{32}+1<2^{64}\) allows distinct 64-bit strings to represent the same residue. Section 7.6 explains why a reserve statement needs a separate integer interpretation.

The last example includes 6,144 modeled ciphertext bytes, 15,345 bytes for \(G_{\mathrm{sum}}\), 19,335 bytes for \(Q_{\mathrm{lde}}\), 29,616 bytes for the witness multiproof and 36 bytes assigned to transcript and nonce information.

The arithmetic totals follow from the component model. A concrete codec would additionally settle representation rules for roots, indices, capability openings, tags, lengths, polynomial padding and any information regenerated by the verifier.

A useful progression is to retain the parameterized model, derive frontier counts from actual query sets, reconcile component counts with independently serialized examples and establish worst-case bounds where a consumer requires them.

### 9.4 Determinism and interoperability

The reference uses deterministic examples extensively. This is desirable for explaining arithmetic and reproducing failures.

A deterministic fixture and a protocol's source of private randomness have different responsibilities. A fixture should specify every input needed to reproduce its result. A deployed protocol must satisfy the distributional requirements of its own specification.

`_term_sha256` gives symbolic expressions a recursive digest representation. It distinguishes several Python and SymPy types, sorts children for selected commutative operations, and falls back to `repr` for other objects.

This is a useful implementation technique for reproducing symbolic examples within a known environment. A portable transcript needs an independently specified interpretation of types, names, order, nesting, lengths and field elements.

The two-phase transcript example is an appropriate place to document these responsibilities. Each public input and each commitment should have a defined point of introduction. The relation between symbolic terms, encoded bytes, challenge derivation and verifier reconstruction should be inspectable without relying on a particular Python object printer.

## 10. A layered reference architecture

### 10.1 The purpose of the kernel

The common kernel should be small enough that a reader can understand its semantics without understanding every application.

Its responsibilities are framing arithmetic, typed representations, coordinate geometry, sparse reconstruction and the interface between values and commitments.

It should be possible to use the kernel to explain an unweighted authentication path without constructing a field extension. It should also be possible to reuse the geometry in a column commitment without importing a wallet policy or an encapsulation profile.

A useful dependency structure is the following.

```text
Framing definitions           Coordinate and interval definitions
        │                                  │
        └──────────────┬───────────────────┘
                       │
          Typed nodes and fiber interface
                       │
            Canonical reconstruction
                       │
        ┌──────────────┼────────────────────┐
        │              │                    │
  Signature models   Transparent       Capability and
  and witnesses      accounting        column commitments
        │              │                    │
        └───────┬──────┘             Field and polynomial
                │                     representations
          Application policy                 │
                                     Constraint relations
                                              │
                                     Proof representations
                                              │
                                     Combined applications
```

The dependency diagram expresses conceptual responsibilities. Field arithmetic can be independently reusable. The diagram does not require every subject to become a separate Python module.

The symbolic presentation, worked examples and assurance functions should consume the relevant definitions across these layers. They should remain distinguishable from the definitions they demonstrate.

### 10.2 A narrow common interface

The existing `FiberMonoid` protocol is a strong starting point. Its methods express three responsibilities that may eventually deserve separate views.

1. A carrier description supplies the zero value, admissibility conditions, semantic operation and projection.
2. A wire description supplies representation widths, wire validation, occupancy conventions and symbolic or concrete encoding.
3. A reconstruction description explains how parent representations are obtained and which supplementary evidence is required.

The value of these views is conceptual clarity. A verifier that only reconstructs public nodes need not acquire an interface capable of constructing private witnesses.

A stronger type-level separation could use different interfaces for representations calculated from children and representations accompanied by external evidence. The current Boolean `is_homomorphic_wire` keeps the Python implementation compact. A richer distinction becomes justified when a concrete consumer needs to express additional parent-resolution rules or prove exhaustiveness.

The project can retain the simpler protocol while documenting its laws precisely. Introducing a hierarchy of abstractions before observing those needs would make the reference harder to learn.

### 10.3 How the repository divides the work

The layers above describe concepts. The repository assigns them to a small number of parts, each with its own kind of evidence.

|Part|Responsibility|
|---|---|
|`pq_slice_algebra.py`|The definitions, the continuous exposition and the executable laws, in one importable file|
|`lean/`|Theorems about slice geometry and reconstruction (`Slice.lean`), block counts and channel sums (`FiberFraming.lean`), and signed limbs and centered lifts (`IntegerEncoding.lean`), quantified over all inputs that meet their hypotheses|
|`docs/*-concordance.md`|Comparisons with BIP-363 material and with external benchmark contracts at pinned revisions|
|`tests/`|Recomputed entries of the concordance tables, and behavior that a normal run does not reach|
|`scripts/gate.py`|One command that runs the batteries in sequence and records what was measured beside each result|

The parts support one another. The block count of the public-key compressor is a law in Act I, a row in a concordance, a value recomputed by a focused test and the subject of a Lean theorem. A disagreement among them points to the assumption that needs attention.

The independent specification used to establish agreement stays logically separate from the code it checks. Act III builds its reference tree node by node and compares it with the output of `climb_slice`. Sharing the reconstruction algorithm with its reference calculation would reduce the value of that comparison.

`climb_slice` serves three tree roles, the outer authentication tree, the capability tree and the column tree. The opening helpers `open_column_multiproof` and `open_sheaf` construct the spine and frontier again for themselves. Section 4.2 gives the one mathematical definition behind all three, and a change to it has to be made in each place.

There is also a distinction between the number of merges and the complexity of the implementation. The level traversal in `climb_slice` selects the spine coordinates at each height and sorts them. Grouping the coordinates by height would reduce this overhead. The present form keeps the relationship to the inductive proof obvious, and a faster traversal becomes attractive when a measured consumer warrants the extra refinement argument.

### 10.4 One executable narrative

`pq_slice_algebra.py` contains both reusable definitions and a continuous mathematical exposition. Act 0 is the library, and Acts I–XIII exercise it in order. A reader can follow a claim from its motivation to its implementation and examine the associated examples without leaving the file.

The [contributing guide](https://github.com/avanturineluck/pq_slice_algebra/blob/main/CONTRIBUTING.md) keeps this form on purpose, and the arrangement has a cost. The file carries cross-cutting state. `_DISPLAYED_EXPRS`, `_SCOPES` and `_CHECKS_PASSED` support presentation and auditing, and Act XII consumes information from Act XI. Dividing the file into packages would change module discovery, initialization, namespace visibility and the population of objects audited. Any such division would need to preserve that coverage through explicit inputs.

The closing audits check symbolic arities, glyph discipline and selected representation and geometry conditions. The last of these covers five fibers and two production-labelled geometries. That is a concrete coverage set, and the printed law states its size so that a reader knows how large a population was examined.

### 10.5 Symbolic and concrete domains

Symbolic exploration benefits from expressions that stand for unknown values. A concrete verifier benefits from strict bounds and complete validation.

The source accommodates both using shared Python interfaces, including unions between concrete integers and symbolic expressions. It already employs additional concrete checks in the transparent verification path.

A long-term architecture should expose the distinction at the appropriate boundary. Mathematical expressions can carry variables, assumptions and unresolved constraints. A decoded wire object should have a defined type, width, canonical representation and validation result.

This distinction also clarifies the role of `assert`. Assertions are useful for executable examples and internal mathematical premises. A concrete input-validation contract needs defined behavior independent of interpreter optimization settings.

## 11. Candidate invariants for design review

The following properties are proposals. None has the status of an adopted repository requirement. Each is stated with a scope and a reason so that its consequences can be evaluated before implementation depends on it. The [contributing guide](https://github.com/avanturineluck/pq_slice_algebra/blob/main/CONTRIBUTING.md) lists the same six proposals as open for discussion. A theorem or an executable check that supports one of them does not ratify it.

### One structural cut for an ordered selection

**Proposed property.** Let \(\mathcal T_{\mathcal A}\) be sibling-closed, full binary down to its terminal partition, and let \(\mathcal S\) be a nonempty set of its terminals. Descent stops at each selected terminal, even when it is an internal node of the underlying tree. No strict descendant of that terminal enters the cut. The set determines one ancestor spine and one structural sibling frontier, independently of enumeration. A canonical wire sequence lists the selected intervals from left to right and rejects duplicates and departures from that order. The spine, frontier and hidden interior partition the declared tree, and the frontier cardinality satisfies \(f=p-2s+1\).

**Reason.** This is the common mathematical basis of outer authentication, capability disclosure and column multiproofs. It permits independent implementations to agree on which positions are relevant before they encode or hash any value.

**Scope and cost.** The definition requires a precise tree universe, terminal convention, coordinate bounds and treatment of empty positions. Empty selections need a separately specified interpretation where supported.

### A valid opening reconstructs its source

**Proposed property.** Given a well-formed tree constructed under a deterministic ordered merge, the authentic values at a selected cut and the declared interpretation of omitted empty positions reconstruct the source values at every spine coordinate, including the root. Every merge must be admissible, including all non-overflow checks. For opaque fibers such as `CosetCodewordFiber` and `SheafSliceMonoid`, supply authentic internal parent commitments in `spine_hints` at exactly the active internal spine coordinates. The child commitments alone do not determine those parent representations.

**Reason.** This expresses the primary functional obligation of a slice independently of hash security. It supports a shared inductive proof and concrete interoperability examples.

**Scope and cost.** The theorem concerns valid openings and admissible operations. The rejection behavior for malformed encodings and the security meaning of a matching root require additional statements.

### Occupancy survives representation

**Proposed property.** An absent node is distinguishable from every active node, including an active zero-valued payload or an in-band zero digest. Only a pair of absent children permits the designated empty collapse. Conversely, every successful merge with at least one active child yields an active parent, including when its value is zero. Activity therefore propagates from an opened active terminal to the root.

**Reason.** Reconstruction depends on tree topology as well as numerical values. A zero accounting contribution can still carry an authorization, a commitment or another application meaning.

**Scope and cost.** Each concrete representation must define the encoding of absence, the validation of occupancy and the treatment of unused or reserved representations. Dense profiles may discharge the property through their construction.

### Representation changes preserve the declared value law

**Proposed property.** Each supported fiber specifies an admissible semantic domain, an interpretation of its carrier and a zero element. Every successful merge represents the declared combination of the child values. A representation claiming direct wire homomorphism additionally supplies the corresponding wire equality. The interpretation and wire projection preserve the distinguished points, \(\sigma(0_V)=0_{\mathrm{sem}}\) and \(\tau_v(0_V)=0_W\). The semantic operation is associative and has \(0_{\mathrm{sem}}\) as its two-sided identity, so regrouping a cut and inserting empty contributions preserve its ordered aggregate.

**Reason.** This captures what unit, transparent and opaque instances genuinely share while allowing checked addition and representation-dependent transformations.

**Scope and cost.** Every instance needs its own admissibility and equality definitions. An opaque projection needs an explicit statement of how its semantic relation is established when verification requires it.

### A concrete representation has one declared meaning

**Proposed property.** For a specified protocol profile, accepted serialized objects have a unique interpretation under the declared widths, field ordering, domain identifiers, occupancy conventions and coordinate rules. The encoding of an admissible object decodes to that object. For every accepted byte string `b`, canonical encoding also requires `encode(decode(b)) = b`. Rejecting alternate encodings of the same object removes this source of representation malleability.

**Reason.** Cross-language reproduction, cost accounting and formal refinement rely on agreement about what the bytes mean. Abstract set normalization and validation of a serialized sequence have distinct responsibilities.

**Scope and cost.** This proposal concerns concrete protocol representations. Symbolic expressions remain free to have multiple presentation forms. Existing external specifications retain authority over their own encodings.

### Evidence is evaluated against its intended statement

**Proposed property.** A composed verifier identifies the independently supplied public inputs and the authenticated derivation of each subordinate commitment, relation and application parameter used in its decision.

**Reason.** Root reconstruction, selective opening and arithmetic verification become composable when the statement connecting them is explicit. This also permits a reviewer to identify exactly which conclusions each successful verification supports.

**Scope and cost.** The proposal requires an application-level statement definition. It does not prescribe one universal transcript or imply a particular cryptographic security theorem.

### What an authenticated slice tells its caller: two end-to-end traces

A caller holds the root of an eight-leaf column tree and requests \([5,1,5]\). The opening routine sorts and deduplicates the request to \([1,5]\). At height zero the missing siblings are leaves 0 and 4. At height one the two reconstructed parents need siblings 1 and 3. The resulting height-two nodes are siblings of each other, so the four frontier coordinates are \((0,0),(0,4),(1,1),(1,3)\). The verifier checks the exact set of opened columns and compares the reconstructed root with the root the caller supplied. A different root, an extra column or a missing column defeats that check. The native proof carries an ordered sequence. Even when the caller permits custom queries, the verifier rejects \([5,1]\) and \([1,1,5]\).

Now let a zero-weight key sign at leaf 2 in a tree of depth two. An empty left policy subtree contributes zero, as does a present subtree of weight zero. Only the present subtree supplies an authenticated frontier node at \((1,0)\). With the remaining frontier weight zero, that node satisfies the crown comparison. In its absence the verifier evaluates the ordinary clauses, and a clause requiring one vote from the zero-weight key fails.

The same distinction survives a change of representation. Encode four zero slots and merge the resulting codeword with an unallocated sibling. The merge refreshes the mask while preserving the four slot values. The parent still has a column root, so the caller can open its capability and reconstruct the sheaf root. The caller supplies that root independently and binds the committed column to the parent coordinate and capability. Requiring coverage of every committed column makes a missing binding a verification failure. An absent branch has no capability root to open.

### What should remain outside the invariant set

The numerical width of a particular profile, a particular field tower, a selected mask dimension, the number of example acts, a favored programming language and a benchmark ranking objective may all be important design choices. Their authority belongs to the profiles and environments that give them meaning.

A 32-byte representation is particularly valuable under the modeled SHA-256 frame. Making that width a universal law of authenticated slices would unnecessarily constrain applications with different physical or abstract primitives.

Likewise, a privacy guarantee, a signature security bound or a chosen-ciphertext security claim requires a fully specified proposition and its own argument. These claims should retain their individual hypotheses and evidence.

## 12. The structural core in Lean 4

### 12.1 What the library proves

The [Lean library](https://github.com/avanturineluck/pq_slice_algebra/blob/main/lean/README.md) states the coordinate geometry, the reconstruction agreement, the block arithmetic and the signed integer encoding of this paper as 36 public theorems for Lean 4 (`v4.33.1`). It imports only `Init`. Its proofs contain no admissions and no custom axioms. Its statements are independent of SymPy, a particular random oracle, Bitcoin consensus rules and any selected proof system, so they can be useful to several implementations.

`Slice.lean` contains 18 of the theorems.

|Subject|Theorems|
|---|---|
|Width, bounds and parent intervals|`leafInterval_width`, `leafEnd_le_two_pow`, `parent_interval_partition`, `parentCoord_contains`|
|Nesting and canonical order|`dyadic_intervals_disjoint_or_nested`, `strictlyOrdered_pairwise_disjoint`, `canonicalCut_nodup`|
|Partition and frontier count|`cut_partition_trichotomy`, `frontier_antichain_disjoint`, `cut_frontier_count_identity`|
|Ancestors and authentication paths|`ancestorCoord_reaches_root`, `fxmssClimb_authPath_eq_evalSubtree`, `fxmssClimb_reaches_root`|
|Reconstruction from a boundary|`reconstructFromBoundary_eq_evalSubtree`, `reconstructFromBoundary_root_eq`, `evalSubtree_all_empty`, `columnMultiproof_binds_external_root`, `reconstructFromBoundary_singletonAuth_eq_fxmssClimb`|

`FiberFraming.lean` contains 14.

|Subject|Theorems|
|---|---|
|SHA-256 block counts|`uncachedBlocks_single_block_iff`, `onlineBlocksCached_eq_pred_uncached`, `onlineBlocksCached_one_iff`, `tPlus_block9_slack_iff`, `tPlus_byte34_crosses_block10`, `channelSpec_fits_block9_slack`|
|Presence and projection|`active_zero_ne_empty`, `mergeSparseNode_empty_empty`, `project_evalSubtree_hom`|
|Channel conservation|`rangeSum_append`, `evalSubtree_weight_eq_rangeSum`, `reconstruct_conserves_channel_sum`|
|Checked sums|`checkedAdd_assoc_of_sum_le`, `checkedEvalSubtree_eq_some_of_rangeSum_le`|

`IntegerEncoding.lean` contains the remaining 4.

|Subject|Theorems|
|---|---|
|Signed 64-bit limbs|`decodeSignedLimbs64_encodeSignedLimbs64`, `encodeSignedLimbs64_none_of_out_of_range`|
|Centered lifts|`centerLiftMod_recovers_signed_range`, `centerLiftMod_neg_endpoint_fails_of_le`|

The parent statements deserve care. A parent represents a larger interval. Its two children divide that interval exactly, and parent formation preserves containment of the original terminal interval.

The cut statements concern a canonical, nonempty selection. A valid coordinate that is not strictly below a selected terminal belongs to exactly one of the spine, the frontier and the hidden interior. Distinct frontier coordinates cover disjoint intervals. The counting theorem lists the spine and the frontier without repetition and proves \(2s+f=p+1\), which is the identity \(f=p-2s+1\) of Section 4.3 written without subtraction.

The checked sums refuse a result above a declared bound. Three weights whose sum stays within the bound give the same result under both groupings. The checked evaluation of a subtree returns its range sum exactly when that sum is within the bound.

The coordinates and weights are mathematical natural numbers. A bounded machine coordinate needs separate arguments concerning shifts, index widths, address arithmetic and validation. The correspondence between the Lean definitions and the Python functions is documented and can be inspected. It has not itself been proved.

### 12.2 Authentication paths

`fxmss_climb` is a compact special case of reconstruction.

At each iteration, the parent index is the integer quotient of the child index by two. The parity of the child index determines the order of the two digest arguments. An authentication path of length \(D-h\) reaches the root coordinate when the starting coordinate is admissible. A singleton selection has one sibling position for each remaining level.

The theorem `fxmssClimb_authPath_eq_evalSubtree` proves that folding honest siblings onto a densely evaluated subtree yields the dense ancestor after any number of steps. `fxmssClimb_reaches_root` specializes the result to a full path. The library also proves the UXMSS(2) shapes of Act V as examples, with their heights translated down by 253.

The generic reconstruction agrees with the same dense evaluation, so the two procedures meet at a common reference value. The theorem `reconstructFromBoundary_singletonAuth_eq_fxmssClimb` joins them directly. For a valid starting coordinate and a list of \(D-h\) siblings, the generic reconstruction of the singleton boundary equals the dedicated authentication-path fold. The siblings need not come from an honest tree.

Both sides of that equation use the same merge function. The theorem therefore does not equate distinct symbolic hash constructors that happen to occupy the same tree edge. Applying it to two implementations requires a separate argument that their merge functions agree.

### 12.3 Column multiproofs

For a dense column tree, all selected columns have height zero. The public selection determines its ordered leaf positions, expected sibling frontier and ordered parent operations.

The theorem `columnMultiproof_binds_external_root` covers honest column data. For a valid boundary, comparing the reconstructed value with a caller's root is equivalent to comparing the densely evaluated tree with that root. In the Python reference, `expected_root` supplies the external value. A successful reconstruction against a root carried inside the same proof is a different proposition.

Three input domains remain distinct.

- A mathematical set of selected positions.
- A sequence representing the selected positions in a specified external encoding.
- A proof object whose opened values and frontier are checked against the public selection.

The source helpers canonicalize abstract column inputs using `sorted(set(...))`. The native verifier separately checks ordering and uniqueness of its query list. Both choices are appropriate when their input domains are explicit. The Lean theorem speaks about a boundary and leaves both forms of input handling outside its statement.

### 12.4 What remains open

The library is a structural core. The following results are outside it.

- **Input handling.** Normalization of query sets and rejection of malformed selections, boundaries and frontiers need their own statements.
- **Opaque spine hints.** For opaque fibers the parent commitments are supplied as evidence. A refinement should relate those supplied values to the tree they claim to describe.
- **Cryptographic security.** No theorem here is a reduction to a hash, signature, commitment or encapsulation assumption.
- **Machine semantics.** Nothing here concerns RV64IM execution or any compiled program.

### 12.5 Independence from benchmark environments

The Lake files at `shrincs.golf` (`23a85bd2`) and `commit.golf` (`50c9c5c2`) pin the same `riscv-zkvm` revision and different VCVio revisions. The `shrincs.golf` toolchain at that revision specifies Lean 4.33.1, the version used here. The `recursion.fast` documentation at `58c98d9a` describes a Lean 4.36.0 environment.

Simple definitions, explicit assumptions and a dependency on `Init` alone keep these differences small. Each connection to an external project can use its own pinned environment and prove the appropriate refinement.

The desired result is a theorem whose meaning survives a change in surrounding software. The proof of compatibility with any particular external contract remains separately identifiable.

## 13. The relationship to BIP-363

The strongest contribution to BIP-363 is a precise and independently reproducible account of selected constructions.

Three kinds of material should remain visibly distinct.

|Material|Authority and purpose|
|---|---|
|Normative BIP-363 text|The identified specification revision determines protocol requirements|
|Reference correspondence|An independently inspectable account of how a specified construction is represented and exercised|
|Independent research|Generalized slices, accounting, recovery layouts, capability composition, polynomial proofs and encapsulation experiments|

Acts I and IV–VI contain much of the material relevant to a SHRINCS correspondence. Act I also contains independent domains, so its 29 frames are the combined vocabulary of the symbolic reference. The [SHRINCS concordance](https://github.com/avanturineluck/pq_slice_algebra/blob/main/docs/shrincs-concordance.md) classifies each frame as a correspondence to BIP-363 or as an extension developed here.

Act I can also compare its byte derivations with a live `shrincs.py` reference module, which is not part of this repository. Every run reports the outcome on one line, `SHRINCS_BRIDGE_STATUS=<status>`.

|Status|Condition|Effect|
|---|---|---|
|`standalone`|`PYTHON_NO_SHRINCS_IMPORT=1` is set|The module is not imported, and the 80 other laws run|
|`absent`|No `shrincs` module is on the import path|The comparison is skipped, and the 80 other laws run|
|`exercised`|The module was imported and both comparison laws hold|Constants, address lengths, a deterministic key generation, three signing and verification cases, and rejection after a changed message or context are checked, for 82 laws in total|

The bridge fails closed. A module that exists but cannot be imported, that lacks one of its own dependencies or that fails a comparison stops the run with an error. It is never reported as absent. The gate option `--require-shrincs` turns any status other than `exercised` into a failure.

The status line does not identify the revision of the module it compared. A reader who cites an `exercised` result should record that revision beside it.

The concordance supplies deterministic vectors for the tagged-hash prefixes, the constant-sum chain count and the UXMSS(2) and BXMSS(1) authentication paths. Vectors with exact framed bytes, selected intermediate values and expected outputs would extend it naturally. Synthetic fixtures suffice for that purpose.

Such explanations should give a reviewer an immediate answer to a practical question. If a byte sequence or result differs between implementations, which assumption, field definition or operation is responsible?

Normative changes belong to the specification's own review context. Generalized applications can evolve independently of consensus-facing material. Where this model and the specification differ, the specification is right and the difference is a defect in the model.

## 14. The relationship to the Layr-Labs benchmarks

The four benchmark families offer distinct settings in which a precise representation and a structural theorem can be valuable.

Their acceptance contracts provide a useful discipline. A mathematical construction, an executable implementation, a formal certificate and a measured result are independently identifiable objects.

The comparisons below refer to fixed upstream revisions, and each upstream repository keeps the authority over its own contract. Nothing in this repository is a submission to any of the four benchmarks or a certificate for one.

### 14.1 `shrincs.golf` — Framing and stateless authentication

The [shrincs.golf contract at 23a85bd2](https://github.com/Layr-Labs/shrincs.golf/blob/23a85bd26d7dcafa2be1dc2492bf3ab50a194fc4/RULES.md) asks for a stateless hash-based signature scheme expressed through three RV64IM images for key generation, signing and verification.

The message and secret key each occupy 32 bytes. The public key occupies 16 bytes. The signature has a declared size \(S\) of at most 16 KiB.

The specified HASH operation accepts a positive multiple of 64 bytes and returns a 32-byte oracle result. One invocation is one oracle call, while its compression charge depends on the input length. The documented price is 130 cycles per compression.

The verification requirements include

\[
C\leq200S,\qquad 5024N_{\mathrm{verify}}\leq4121S.
\]

Both limits cover the relevant universal verification behavior, including work before failure or rejection. The contract separately specifies completeness, signing lifetime, key-generation and signing tail bounds, termination and a classical single-user strong-unforgeability experiment in its shared random-oracle model.

Execution is deterministic for fixed inputs and oracle. The classical random-oracle security target is 127 bits. The signing lifetime of \(2^{40}\) messages matches the \(Q=2^{40}\) hypertree budget in Act VI, giving the two analyses a common scale for counting signatures.

Ranking prioritizes signature size and then the combined size of the three program images.

Several correspondences are useful.

- The SHA-256 framing examples clarify field ordering and block boundaries.
- The chain examples distinguish fixed chain work from other sources of cost.
- The FXMSS examples explain coordinate-based authentication paths.
- The Lean theorems on intervals and authentication paths give a structural correctness argument a starting point.
- The optional reference bridge compares selected constants, lengths and signing cases with a live implementation.

Several differences are equally important.

The source's cached first SHA-256 block does not automatically exist in the benchmark oracle interface. The modeled stateful signature lengths are conditional on a path depth, while the benchmark declares a signature size. The modeled composite key and the challenge public key have different shapes. Stateful terminal allocation does not directly implement the documented stateless signing interface.

The [SHRINCS concordance](https://github.com/avanturineluck/pq_slice_algebra/blob/main/docs/shrincs-concordance.md) works through these points. It tabulates the cached and uncached block counts of every frame and sets out how the oracle charges for compressions. It also evaluates the verification limits at \(S=5777\), the model's stateless signature size, purely for scale. At that size the second limit allows at most 4,738 compressions.

A full benchmark entry would require its own scheme under the exact oracle and machine definitions, with proofs for the delivered images and the complete certificate.

### 14.2 `commit.golf` — Canonical openings and machine refinement

The commitment benchmark presents the clearest opportunity to reuse the generic tree mathematics.

The logical vector in the [commit.golf contract at 50c9c5c2](https://github.com/Layr-Labs/commit.golf/blob/50c9c5c2036399825f78b90d0d49427744f5bc40/RULES.md) contains \(2^{24}\) leaves of 256 bytes each. A full vector therefore occupies 4 GiB. The commitment occupies 32 bytes, and the scored opening selects 128 distinct positions.

The contract supplies a fixed ideal compression function of 64 or 96 input bytes, depending on the track, and a 1,600-bit forward and inverse permutation. The compression price is eight cycles. The permutation price depends on the track.

The product objective is

\[
(\mathrm{commitCycles}+\mathrm{openingCycles})\cdot\mathrm{proofBytes}.
\]

The corresponding Pareto objectives retain the work and proof-size components separately.

`ColumnMultiproof` supplies an accessible example of the relationship between a full tree, selected positions, a frontier and a reconstruction. The mixed-height counting identity offers a way to reason about how opening size varies with position selection. For a binary tree with \(D=24\) and \(t=128\), the frontier ranges from 17 to 2,176 positions, as Section 4.6 derives. The contract leaves the internal tree shape open, so these counts describe one possible design.

A complete implementation would also need a specified trapdoor representation, the required little-endian position encoding, image and memory refinement, query accounting, termination and the appropriate worst-case bounds.

There is a useful boundary case. The commitment contract covers opening cardinalities including zero, while the generic `climb_slice` and column-opening helpers are defined for a nonempty selection. A commitment application needs to specify the zero-position case explicitly. The nonempty reconstruction theorem can retain its natural domain.

The commitment contract also distinguishes position binding from extractability and specifies a particular statistical hiding experiment. These definitions matter independently of the tree's reconstruction correctness.

Private randomness for the 120-bit statistical hiding target is available through `t0=2`, which is forbidden in `check`.

The [commit.golf tree at 50c9c5c2](https://github.com/Layr-Labs/commit.golf/tree/50c9c5c2036399825f78b90d0d49427744f5bc40) contains six submission directories.

- `submission/`
- `submission-pareto/`
- `submission-commit-golf-64-32-product/`
- `submission-commit-golf-64-32-pareto/`
- `submission-commit-golf-96-32-product/`
- `submission-commit-golf-96-32-pareto/`

Each of them holds `Solution.lean`, `claim.json` and `programs.json`. The presence of these files shows what has been committed to the tree. Whether an entry satisfies the contract is decided by the benchmark's own verifier, and this paper reports no certificate result for any of the six.

The salted Merkle construction in `submission/` is a concrete object against which a dense opening can be compared with its sparse reconstruction. Another generic Merkle construction would add little to it.

The [column and coset concordance](https://github.com/avanturineluck/pq_slice_algebra/blob/main/docs/commit-recursion-concordance.md) demonstrates small openings of an eight-leaf tree with their exact frontier coordinates. Its tests check them against an external root and reject altered leaves and altered frontier values. It also records how positions are read. `verify_column_multiproof` treats the expected columns as a set, `verify_native_coset` accepts only sorted and distinct positions, and the contract supplies sorted unsigned 64-bit little-endian indices. Connecting these statements to the benchmark's executable and Lean definitions is separate work.

### 14.3 `recursion.fast` — Proof interfaces and reproducibility

The recursive prover documented in [recursion.fast at 58c98d9a](https://github.com/Layr-Labs/recursion.fast/blob/58c98d9ae4a8b44c6fe79f7a75d7cfe06b75bc13/README.md) consumes a sequence of 16 batches, each containing \(2^{17}\) fresh 32-byte blocks, and incorporates the corresponding Ethereum Keccak-256 Merkle computation into a continuing proof.

The repository describes a fast x86-64 assembly prover and Lean definitions for the verifier, honest prover, extractor and certificate. It specifies an 8 GiB prover memory allowance, a 1 MiB output limit and a 64 ms verifier limit using its stated median measurement.

Its two principal size interpretations concern the final proof and the largest proof in the sequence. Prover time and proof size are separately meaningful objectives.

The documented signed-oracle arrangement also requires byte-for-byte agreement between two forms of execution. This gives portable representation and deterministic behavior unusual importance.

The most relevant material in `pq_slice_algebra` is the decomposition of a proof object into public inputs, commitments, query positions, coefficient data and verification procedures.

The [column and coset concordance](https://github.com/avanturineluck/pq_slice_algebra/blob/main/docs/commit-recursion-concordance.md) breaks the modeled proof into its byte components and names the parameter on which each total depends. Reconciling such components with a specified byte representation, making replay conditions explicit and identifying the owner of each public input are the parts of this work that carry over to a recursive setting.

The native coset examples do not establish the benchmark's recursive relation, Keccak semantics, extractor theorem, signed-oracle behavior or assembly resource bounds.

Any implementation-level proposal should begin with the trusted contract, proof format, harness and applicable toolchain. The upstream README identifies these responsibilities, while their complete definitions lie in additional upstream files.

### 14.4 `hermite-svp` — Defensive representation and encoding

The relevant overlap is signed integer representation.

The machine interface documented in [hermite-svp at f07becf1](https://github.com/Layr-Labs/hermite-svp/blob/f07becf105b498dd398432d0f7c419c0ffa5da71/README.md) uses fixed-width two's-complement integers. Limbs contain 64 bits, the least significant limb appears first, and bytes within each limb are little-endian. Negative values are sign-extended to the declared slot width.

The Python reference contains two's-complement bit-plane decomposition, modular recomposition, unsigned limb extraction and little-endian bit decomposition.

The [integer concordance](https://github.com/avanturineluck/pq_slice_algebra/blob/main/docs/hermite-integer-concordance.md) compares these representations and states where each one returns the integer it was given. For bit width \(b\), centered lifting modulo an odd \(p\) recovers every signed value exactly when \(2^b<p\). At four bits, all sixteen values survive at \(p=17\), while at \(p=13\) the values \(-8\) and 5 share a residue.

At \(b=4\) and \(p=16\), the integers \(-8\) and \(8\) share a residue. Centered lifting chooses the positive midpoint \(8\), so the most negative four-bit input returns as \(8\).

The concordance's deterministic fixtures cover zero, one, negative one, both signed endpoints at one and two limbs, and \(2^{63}\), the first positive value that needs a second limb. The accompanying test encodes and decodes each fixture, widens it by sign extension and rejects values just outside the range.

The same document follows the limb carries of the Act IX reserve example. It gives the bounds under which each column equation modulo the prime 16,465,921 implies an equation of integers.

The Lean module [IntegerEncoding.lean](https://github.com/avanturineluck/pq_slice_algebra/blob/main/lean/PqSliceAlgebra/IntegerEncoding.lean) proves the general statements behind these finite checks. For a positive number of limbs \(w\), every integer in the signed range of \(64w\) bits encodes into \(w\) limbs, each below \(2^{64}\), and decodes to itself. An integer outside that range has no encoding, and neither does any integer when \(w=0\).

A separate pair of theorems relates a signed integer to its residue. Centered lifting recovers every signed \(b\)-bit value when \(p\) is odd and \(2^b<p\). When \(p\) is positive and \(p\leq2^b\), it fails at the negative endpoint \(-2^{b-1}\). At four bits, \(-8\) is lifted to \(-8\), 8 and 5 for the moduli 17, 16 and 13.

The two pairs have different domains and different meanings. The first concerns a stored representation, and the second concerns an explicitly chosen modulus.

This connection is confined to representation, buffer interpretation and functional correctness. It carries no claim concerning a lattice-solving method or benchmark performance.

## 15. Place in a shared community endeavour

### 15.1 Work done in the open

Post-quantum signatures for Bitcoin are being worked out in public by many people, and in several kinds of artifact. Specification authors settle bytes and failure cases. Implementers make those bytes fast on real machines. Benchmark maintainers write contracts precise enough for a stranger to meet. Proof engineers turn claims into statements that a kernel can check. `pq_slice_algebra` is a small contribution among these, and it exists because of the others.

Its subject comes from them. The SHRINCS constructions belong to the work around `BIP-363`. The `Layr-Labs` benchmarks sharpened the rest. `shrincs.golf` puts a price on every compression, `commit.golf` asks what an opening really costs, `recursion.fast` asks two executions of a prover to agree byte for byte, and `hermite-svp` states exactly how a signed integer sits in memory. Each of those questions led to a page of this reference that would otherwise be vaguer or missing. We are grateful for the care that went into writing them down.

### 15.2 A bridge between three ways of being precise

Each kind of artifact is demanding to read alone. A prose specification leaves the reader to work out block boundaries. An optimized program shows what happens, while the reason may survive only in its author's memory. A mechanized proof settles a statement, and assumes the reader already sees why it is the right statement to settle.

This reference tries to be useful in the space between them. The same idea can be met as an explanation, as a law that runs and, for some ideas, as a theorem.

|Idea|Explanation|Executable check|Lean theorem|
|---|---|---|---|
|The public-key compressor has 33 spare bytes|Section 2.1|Act I|`tPlus_block9_slack_iff`|
|Reconstruction agrees with the full tree|Section 4.5|Act III|`reconstructFromBoundary_root_eq`|
|An authentication path reaches the root|Section 12.2|Act V|`fxmssClimb_reaches_root`|
|A column opening is compared with an external root|Section 6.2|Act X|`columnMultiproof_binds_external_root`|

Someone who starts in one column can cross to another. An implementer who doubts a block count can run the law. A reader of a proof can find the engineering reason for its hypothesis. A specification author can see which sentence of prose a boundary case depends on.

### 15.3 Building blocks to take away

The material is meant to be taken apart and reused.

- **Framing tables.** All 29 frames with their lengths, address types and block counts, ready to compare with another implementation.
- **Frontier identities.** The count \(f=p-2s+1\), its largest value for a dense binary tree, its value for an aligned block of leaves, and worked openings with every frontier coordinate listed.
- **Integer concordances.** Conditions under which limb and carry equations over a finite field become equations of integers, and the signed 64-bit limb layout with its recovery bounds.
- **Boundary fixtures.** Small deterministic cases at the edges where implementations tend to differ, such as byte 34 of the compressor slack, an omitted empty sibling, or an integer that needs one more limb.
- **Structural theorems.** Lean 4 proofs that import only `Init`, which keeps the effort of carrying them into another pinned environment low.

Everything is offered under `MIT-0`. A table, a fixture or a proof can be copied into a specification, a benchmark entry, a library or a lecture without asking and without attribution. None of these pieces is large. If one of them saves another contributor an afternoon, it has done its work.

### 15.4 Who decides what

Being useful to several efforts requires being clear about whose word counts.

|Question|Where the answer lives|
|---|---|
|What must a SHRINCS implementation do?|In the `BIP-363` specification and its review process|
|Is a benchmark entry valid, and how does it rank?|With the verifier of the `Layr-Labs` benchmark concerned, applied to a complete submission|
|Why does a construction have this shape and this cost?|This reference offers an explanation, which is open to correction|

`BIP-363` owns the consensus-facing specification. The benchmark verifiers and the complete submissions they accept own rankings and certificates. `pq_slice_algebra` remains a living explanatory reference. It approves no implementation, certifies no entry and settles no question that belongs to the specification.

That modest role is also a freedom. The reference can explore generalized slices, recovery layouts and capability trees without asking anyone else to depend on them, and it can change its mind when a better explanation appears.

### 15.5 Corrections are contributions

Some of what is written here will turn out to be unclear, incomplete or wrong. Learning where is among the most valuable things the community can offer in return. A frame whose classification does not match the specification, a hypothesis that a proof needs and the prose forgot, or a benchmark revision that has moved on are all welcome reports. The [contributing guide](https://github.com/avanturineluck/pq_slice_algebra/blob/main/CONTRIBUTING.md) explains the checks and the conventions for stating evidence.

The hope is simple. A person working on one part of this problem should be able to understand a neighbouring part sooner, and with more confidence about what has been established and what has not.

## 16. Open questions that determine the architecture

### 16.1 What is the semantic carrier of each fiber?

The generic interface would benefit from a precise account of equality and admissibility for each instance.

For unsigned channels, natural-number vectors with an explicit representation bound are a straightforward choice. For codewords, slot equality is a plausible semantic relation. For capability trees, equality may be defined componentwise for the declared capability family.

`SliceNode.is_absent` and `CosetCodeword.is_absent` distinguish structural absence from an active zero payload. An occupied node can carry zero weight, and a codeword encoding all-zero slots still has a column root. Bare tuples in `UnitFiberMonoid` and `TransparentChannelFiberMonoid` retain the value-level `is_zero` test. Two design questions remain open for review. Should an optional carrier represent an unallocated branch? Should the fiber protocol expose a uniform occupancy check?

The principal unresolved choice concerns the relationship between represented zero, absence and an active representation of zero. The carrier, wire and occupancy laws should be argued together.

### 16.2 Which properties belong to the common verifier?

The common verifier has good reason to enforce coordinate validity, canonical ordering, occupancy conventions and root agreement.

Application-specific conditions concerning voting, recovery, disclosure or arithmetic relations belong to their respective statements. The interface between the common verifier and each application should make it difficult for an application to lose the provenance of a reconstructed value.

The present `SliceLayer1Result` is a promising starting point because it retains the reconstruction and the actual merge coordinates.

### 16.3 How should symbolic and concrete statements correspond?

The symbolic reference uses uninterpreted primitives, expression constructors, Python containers and selected concrete SHA-256 operations.

A concrete specification needs explicit codecs and a relation between its byte strings and the symbolic objects. The appropriate degree of abstraction is likely to differ between a BIP correspondence, a mathematical example and a benchmark ABI.

The first concrete encoding should serve an identified consumer. A generalized serialization language would introduce maintenance and compatibility obligations before the common requirements are understood.

### 16.4 Which quantities deserve universal bounds?

The tree geometry admits exact structural counts. The SHA-256 frame has exact block boundaries. Fixed-width representations have exact capacity calculations.

A complete proof-size claim can depend on position placement, omitted empty nodes, coefficient dimensions and the representation of auxiliary evidence. A machine bound additionally depends on memory layout, instruction selection and rejection behavior.

The design needs an explicit choice of quantifiers for each claim. An average, a maximum over an identified finite example set and a bound for every admissible input answer different questions.

### 16.5 Which algebraic examples deserve general theorems?

Several structural results already have Lean proofs.

- Disjointness of canonical mixed-height intervals.
- The partition of a tree by its cut and the frontier counting identity.
- Agreement between construction and sparse reconstruction.
- Agreement between singleton reconstruction and the authentication-path fold.
- Conservation of channel values over a valid boundary, and checked sums under a declared bound.
- Signed integer encoding and decoding under a declared width, and recovery by centered lifting.

Three further examples have particularly favorable ratios of conceptual value to formalization effort.

- Preservation of slot values under the addition of a vanishing-polynomial multiple.
- Nested-coset inclusion and the reduced-remainder constant-term identity.
- Agreement between a small explicit linear relation and its adjoint.

These results can be developed independently of complete signature, proof-system or encapsulation security reductions. Their hypotheses remain useful when those larger arguments are undertaken.

### 16.6 How should the reference communicate uncertainty?

A reference should let a reader determine whether a claim is a definition, a derivation, an executable assertion, an observed result or a formal theorem.

The distinction is especially important when an example uses a deliberately small field, custom query positions, symbolic masks or a simplified cryptographic term. These choices can expose a mathematical relationship clearly. They need a visible interpretation so that readers understand what has been exercised.

A strong reference makes its remaining questions easy to locate.

## 17. Verification in service of the reference

Verification concentrates on observations that protect the meaning of the work. One command, `python3 scripts/gate.py`, runs four batteries in sequence.

|Battery|What it shows|
|---|---|
|`default`|Every law and the closing audits pass without warnings, with the live reference bridge `exercised` or `absent`|
|`standalone`|The same holds with the bridge switched off|
|`focused`|The focused tests in `tests/` pass|
|`types`|The reference, its tests and the repository scripts type-check|

The gate needs Linux with cgroup v2. It records wall time, processor time, pressure and memory for each battery and for the whole run. Its exit code separates a failed battery from an incomplete measurement, and a figure the kernel does not expose is reported as unavailable. The Lean library is built separately with `lake build`.

The checks cover six kinds of agreement.

**Reference correspondence.** The bridge distinguishes a deliberately standalone execution, an absent module and a successful comparison. A module that is present and broken raises an error. Focused tests exercise each outcome.

**Mixed-height agreement.** Act III builds a reference tree with six active terminals of different heights and one empty terminal. For each of the 63 nonempty selections of active terminals, it checks the partition and the counting identity and compares the root, spine and frontier returned by `climb_slice` with the independent construction.

**Column-opening agreement.** The tests open a small complete tree and compare the result with a separately supplied root. They confirm that queries are read as a set, that an opening of another tree fails against the expected root, and that an altered leaf or frontier hash is rejected.

**Concordance agreement.** Each of the three concordance documents has a test module that reads its tables. The tests recompute block counts, frontier counts, proof components, integer encodings and limb vectors and compare them with the printed values. The framing test reads its 29 frames from `reference_call_frames`, the same descriptors that Act I audits. A frame that changes in the source therefore disagrees with the document until the document is updated.

**Statement binding.** `tests/test_statement_binding.py` places its refusals beside accepted cases. It covers a zero coset shift, an omitted policy subtree, a valid proof about another codeword, a ciphertext that differs from the one in the verified specification, and a specification without an encapsulation relation.

**Structural agreement.** The 36 public Lean theorems establish general propositions for which the finite examples provide intuition.

The laws also cover the distinction between absence and active zero, integer-width overflow, authentication-path orientation, changed context, changed arithmetic output and supplementary hint domains.

A full snapshot of console typography would be expensive to maintain and weakly related to these properties. Stable mathematical inputs, expected structural results and selected exact encodings offer a better basis for comparison.

Measurements can establish actual implementation costs. External certificates can establish compliance with their respective contracts. Each kind of verification serves a different engineering decision.

## 18. Publication, licensing and long-term stewardship

The reference, its Lean library, its concordances and this paper are distributed under `MIT-0`. The license permits the material to move into specifications, implementations, documentation and formal developments with minimal administrative overhead.

The paper is maintained as Markdown beside the code and published as a [living edition](https://avanturineluck.github.io/pq_slice_algebra/) compiled from that source. Its line numbers and line counts describe the source in the same commit, and its measured figures name their revision, so a reader can tell which state of the code they belong to. Someone who needs a fixed text can cite the repository revision.

External benchmark code, third-party implementations and normative specifications retain their own ownership and licensing conditions. A correspondence can describe a construction independently while identifying the external definitions necessary to interpret it.

A well-made reference should have several useful entrances.

A signature implementer can begin with the framing table and authentication-path examples. A formal methods contributor can begin with the interval definition and reconstruction statement. A commitment designer can begin with the frontier geometry. An arithmetic researcher can begin with the semantic interpretation of a codeword fiber.

Each reader should be able to stop at the boundary of the subject being investigated.

The long-term value of `pq_slice_algebra` will depend less on the number of cryptographic constructions contained in one executable than on the precision of the relationships it establishes between them.

The common mathematical subject is the authenticated slice. Its geometry determines what must be reconstructed. Its representation determines what must be transmitted. Its semantic interpretation determines which quantities can be combined. Its application statement determines what must be established before a decision is justified.

Keeping these responsibilities explicit gives the program a foundation that can accommodate new representations, new proof systems and new execution environments without requiring their security assumptions to become interchangeable.
