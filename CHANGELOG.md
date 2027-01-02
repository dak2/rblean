# Changelog

## [0.17.0](https://github.com/dak2/rblean/compare/v0.16.2...v0.17.0) (2027-01-02)


### Features

* tell when the hypotheses of a proof contradict each other ([#171](https://github.com/dak2/rblean/issues/171)) ([b98ed7b](https://github.com/dak2/rblean/commit/b98ed7bc9da03a290a29ea0a9d004ac9fffbaa25))


### Bug Fixes

* list examples in the order of the source ([#170](https://github.com/dak2/rblean/issues/170)) ([996809c](https://github.com/dak2/rblean/commit/996809c6e3b9d747fbbd5d0b5add0cc16f88f476))

## [0.16.2](https://github.com/dak2/rblean/compare/v0.16.1...v0.16.2) (2026-12-31)


### Bug Fixes

* accept a type for a block's variable in a theorem ([#172](https://github.com/dak2/rblean/issues/172)) ([71f51b0](https://github.com/dak2/rblean/commit/71f51b08111e6deac75b097fcd50de2bc27bc102))
* fail `rblean axioms` for any axiom that is not Lean's own ([#175](https://github.com/dak2/rblean/issues/175)) ([2fe58cb](https://github.com/dak2/rblean/commit/2fe58cb901ba9f5a009e22fc76f14dae7c33172b))
* refuse a theorem whose conditions never hold ([#169](https://github.com/dak2/rblean/issues/169)) ([9c0291e](https://github.com/dak2/rblean/commit/9c0291e5545627600f0b80ff23809a38cb8d86ec))
* tell the arguments when a counterexample's block raises ([#174](https://github.com/dak2/rblean/issues/174)) ([035702c](https://github.com/dak2/rblean/commit/035702cfc238737c73fe5b6fad82922c1e14feda))

## [0.16.1](https://github.com/dak2/rblean/compare/v0.16.0...v0.16.1) (2026-12-31)


### Bug Fixes

* judge what a counterexample's block returned, not what it became later ([#162](https://github.com/dak2/rblean/issues/162)) ([cfe7e62](https://github.com/dak2/rblean/commit/cfe7e62dd838d61259fb1062449345099b625a1a))
* load a project's modules again after `lake build` ([#168](https://github.com/dak2/rblean/issues/168)) ([9d89550](https://github.com/dak2/rblean/commit/9d895500ae22fd19388777a19b9d752a5160f632))
* pass UInt64 and USize as integers ([#163](https://github.com/dak2/rblean/issues/163)) ([4bd620f](https://github.com/dak2/rblean/commit/4bd620f4ded7c0db221ff73b685b2c3c2f1e0c4c))
* refuse constructors that would be the same Ruby constant ([#165](https://github.com/dak2/rblean/issues/165)) ([36260bd](https://github.com/dak2/rblean/commit/36260bd6904c80ee0769e7e9cc1f186567b6825e))
* refuse every number too large for its type in a theorem ([#166](https://github.com/dak2/rblean/issues/166)) ([26ef434](https://github.com/dak2/rblean/commit/26ef43481a7476412f1370e6266e3fd5985cf959))
* try the source's strings in counterexample ([#167](https://github.com/dak2/rblean/issues/167)) ([965f40f](https://github.com/dak2/rblean/commit/965f40f0c8a892a30ddda646631d125187dfd537))

## [0.16.0](https://github.com/dak2/rblean/compare/v0.15.0...v0.16.0) (2026-12-30)


### Features

* let theorems use a server that is already running ([#136](https://github.com/dak2/rblean/issues/136)) ([5293643](https://github.com/dak2/rblean/commit/5293643be38fcd44d65c8a5434299c6b3c14de10))
* try values next to a theorem's numbers in counterexample ([#157](https://github.com/dak2/rblean/issues/157)) ([d611160](https://github.com/dak2/rblean/commit/d611160713521d729890c5c640afd264f17c2a98))


### Bug Fixes

* exit 1 from `rblean axioms FILE NAME` when the proof uses sorry ([#159](https://github.com/dak2/rblean/issues/159)) ([73fa7f0](https://github.com/dak2/rblean/commit/73fa7f019fb684f3bde9d4f486ddf8176df39146))
* give a counterexample's values to the right variables ([#154](https://github.com/dak2/rblean/issues/154)) ([97cab75](https://github.com/dak2/rblean/commit/97cab750a7e6600f7c49728e1ac816ac5aa2a083))
* keep Ruby's meaning of a difference with powers, quotients or conditionals ([#151](https://github.com/dak2/rblean/issues/151)) ([cdaa02c](https://github.com/dak2/rblean/commit/cdaa02c6e7edd87438fb4ca211c46c0771dcf9e6))
* keep the source's functions in a theorem with a dotted name ([#153](https://github.com/dak2/rblean/issues/153)) ([0ad9fe4](https://github.com/dak2/rblean/commit/0ad9fe4017d4b59ef8d7044be3ba9a862545564f))
* print the version for `rblean --version` ([#160](https://github.com/dak2/rblean/issues/160)) ([de7ef73](https://github.com/dak2/rblean/commit/de7ef7322cab8cb45ee0edaab2a5e1a94223c5d4))
* quote the names that Lean cannot read in a theorem ([#158](https://github.com/dak2/rblean/issues/158)) ([70feee2](https://github.com/dak2/rblean/commit/70feee26691b982e9cde88f14eadae77626638c7))
* refuse a number too large for its type in a theorem ([#156](https://github.com/dak2/rblean/issues/156)) ([791858e](https://github.com/dak2/rblean/commit/791858e1da659c05c5bd8b0c2fc2d516b642bc2d))
* refuse a theorem's block that was edited after it was loaded ([#155](https://github.com/dak2/rblean/issues/155)) ([84aac6a](https://github.com/dak2/rblean/commit/84aac6a6f4484032400d19c11d904ed5171d0148))

## [0.15.0](https://github.com/dak2/rblean/compare/v0.14.0...v0.15.0) (2026-12-28)


### Features

* prove with every definition of the theorem's source ([#148](https://github.com/dak2/rblean/issues/148)) ([b22786e](https://github.com/dak2/rblean/commit/b22786e8801d0ce17c5931b830c74bcb5675cce3))
* say why a theorem is not proved ([#149](https://github.com/dak2/rblean/issues/149)) ([715fe0d](https://github.com/dak2/rblean/commit/715fe0df2a710929f24f541cf9ab8475b4549d0e))


### Bug Fixes

* keep Ruby's meaning of a difference below zero and of call ([#145](https://github.com/dak2/rblean/issues/145)) ([d2ba265](https://github.com/dak2/rblean/commit/d2ba265a8cc5754a79030f9394441d06db6e35bb))
* read a theorem's block from the file it was loaded from ([#144](https://github.com/dak2/rblean/issues/144)) ([ce419bf](https://github.com/dak2/rblean/commit/ce419bf21c1b4819e5447717c4b3abb65fcbb273))
* refuse a hypothesis that a theorem's source adds ([#147](https://github.com/dak2/rblean/issues/147)) ([a46a59e](https://github.com/dak2/rblean/commit/a46a59ebcdbb66c086d46a65f884ab76bf58c525))

## [0.14.0](https://github.com/dak2/rblean/compare/v0.13.0...v0.14.0) (2026-12-27)


### Features

* prove a theorem with a lemma ([#143](https://github.com/dak2/rblean/issues/143)) ([af7630c](https://github.com/dak2/rblean/commit/af7630cc4e56813afb75f98bada5c5d456aa5749))
* prove theorems about recursive functions by induction ([#142](https://github.com/dak2/rblean/issues/142)) ([651df15](https://github.com/dak2/rblean/commit/651df15748694f80f905940598855d9e40e1f026))
* write conditionals in a theorem ([#140](https://github.com/dak2/rblean/issues/140)) ([4948eba](https://github.com/dak2/rblean/commit/4948eba6995f978dc642bba640ca67568287e5ed))
* write nil and splats in a theorem ([#141](https://github.com/dak2/rblean/issues/141)) ([6c73ea6](https://github.com/dak2/rblean/commit/6c73ea60d37a89ff6046199a21461c42a028f65c))


### Bug Fixes

* keep line ends in a theorem's strings ([#138](https://github.com/dak2/rblean/issues/138)) ([1de641b](https://github.com/dak2/rblean/commit/1de641bc3342d9f5fa87f2eabcc703646efe2164))
* raise when Lean's axiom output cannot be read ([#139](https://github.com/dak2/rblean/issues/139)) ([78f1301](https://github.com/dak2/rblean/commit/78f13015d2105e52f0ebda8b844b0ef3518cdb12))
* reject unknown names in a theorem ([#135](https://github.com/dak2/rblean/issues/135)) ([95493b5](https://github.com/dak2/rblean/commit/95493b5fd157b58f78b30ef2238bddb1af1de8e2))

## [0.13.0](https://github.com/dak2/rblean/compare/v0.12.0...v0.13.0) (2026-12-25)


### ⚠ BREAKING CHANGES

* lean.prove(theorem, source) is now theorem.prove, and the source goes to RbLean.theorem(name, source). prove! and counterexample moved the same way.
* prove returns true or false, and RbLean::Proof is gone. Use prove! for the reason.

### Features

* prove theorems without starting a server ([#134](https://github.com/dak2/rblean/issues/134)) ([b3a7ff9](https://github.com/dak2/rblean/commit/b3a7ff9f7476269e0dff85f7518b11df0c03badd))
* return true or false from prove, and find a theorem's counterexample ([#133](https://github.com/dak2/rblean/issues/133)) ([a6f13ff](https://github.com/dak2/rblean/commit/a6f13ffe7397f18c5de64b721e4c745d6cf62fef))


### Bug Fixes

* let bind and counterexample run under strict on Lean 4.37 ([#131](https://github.com/dak2/rblean/issues/131)) ([cad138c](https://github.com/dak2/rblean/commit/cad138c03389e744c4db0d1f78cd989c89b07ac8))

## [0.12.0](https://github.com/dak2/rblean/compare/v0.11.0...v0.12.0) (2026-12-24)


### Features

* build Lean theorems from Ruby expressions ([#126](https://github.com/dak2/rblean/issues/126)) ([4b9b2d6](https://github.com/dak2/rblean/commit/4b9b2d69ab7f837044f9cfca0cb7747a2ed17c49))
* check that a theorem built in Ruby is proved ([#130](https://github.com/dak2/rblean/issues/130)) ([6767790](https://github.com/dak2/rblean/commit/6767790abcd9a258723600ab91c928255403ebd5))
* list declarations and say which are proofs ([#128](https://github.com/dak2/rblean/issues/128)) ([9a0d737](https://github.com/dak2/rblean/commit/9a0d7370a797682e93fff11c2204bed81b5c58b3))


### Bug Fixes

* report every axiom an example depends on ([#127](https://github.com/dak2/rblean/issues/127)) ([4efe064](https://github.com/dak2/rblean/commit/4efe06473aee5b1eb2c42891b28fc82de329b021))

## [0.11.0](https://github.com/dak2/rblean/compare/v0.10.0...v0.11.0) (2026-12-22)


### Features

* generate Except values in counterexample, giving .error as an ExceptError ([#125](https://github.com/dak2/rblean/issues/125)) ([4834355](https://github.com/dak2/rblean/commit/4834355727d55104d0800ba474eb8588e40031c3))
* generate subtype fields of structures and inductives in counterexample ([#124](https://github.com/dak2/rblean/issues/124)) ([82681a4](https://github.com/dak2/rblean/commit/82681a465b634c695d857a6a6ca721e1fd7b8341))
* generate subtype values in counterexample ([#118](https://github.com/dak2/rblean/issues/118)) ([48c162f](https://github.com/dak2/rblean/commit/48c162f0db432e1c25f14c8270a3e1a8c8c915ad))
* pass Std.HashMap through bind and counterexample as a Ruby Hash ([#119](https://github.com/dak2/rblean/issues/119)) ([5a7f666](https://github.com/dak2/rblean/commit/5a7f66638455ffc01b2de4ac6d7aad4b40b4f706))
* pass Std.HashSet through bind and counterexample as a Ruby Set ([#123](https://github.com/dak2/rblean/issues/123)) ([73e6c09](https://github.com/dak2/rblean/commit/73e6c093d8aa9e53f95ec3e65c12c6113be2b95c))
* pass Sum values through bind and counterexample as tagged pairs ([#122](https://github.com/dak2/rblean/issues/122)) ([1586310](https://github.com/dak2/rblean/commit/15863106a488d9a0cb6de0ce88bfa1d09a39d2c5))
* return an Except's value from a bound function and raise on its error ([#121](https://github.com/dak2/rblean/issues/121)) ([38b9914](https://github.com/dak2/rblean/commit/38b9914a4b742e17179c8a36e5e997dbc64305a0))
* treat a property's proof arguments as preconditions in counterexample ([#116](https://github.com/dak2/rblean/issues/116)) ([045d7bc](https://github.com/dak2/rblean/commit/045d7bc90358b76aa1cf23a72c228083c43ad3d9))


### Bug Fixes

* name the type argument bind cannot take ([#120](https://github.com/dak2/rblean/issues/120)) ([5c72cfa](https://github.com/dak2/rblean/commit/5c72cfac2372dfae24ff803fc51cc1b35cfc2630))

## [0.10.0](https://github.com/dak2/rblean/compare/v0.9.0...v0.10.0) (2026-12-20)


### Features

* decide a bound function's proof arguments in Lean ([#114](https://github.com/dak2/rblean/issues/114)) ([e11d091](https://github.com/dak2/rblean/commit/e11d091762254c878f7e91b5cbf7463e409df027))
* generate fixed-width integers, Fin, Char and Vector in counterexample ([#113](https://github.com/dak2/rblean/issues/113)) ([e0a3ac2](https://github.com/dak2/rblean/commit/e0a3ac254c12bfef4ef573ab1f7fefc30a0f1645))
* let structure fields with defaults be left out of new ([#115](https://github.com/dak2/rblean/issues/115)) ([ed0399c](https://github.com/dak2/rblean/commit/ed0399c6cefb58ff23acc65e9cd117bfbe975ce1))
* pass core types Lean has no JSON for through bind ([#112](https://github.com/dak2/rblean/issues/112)) ([2b3a554](https://github.com/dak2/rblean/commit/2b3a554409a710459a4a5d8239f318ab3d05bacc))
* pass subtype values through bind ([#111](https://github.com/dak2/rblean/issues/111)) ([96defeb](https://github.com/dak2/rblean/commit/96defeb1fb3f25f950df33f021befbdbe7ec3478))


### Bug Fixes

* bind types whose parameters are implicit ([#108](https://github.com/dak2/rblean/issues/108)) ([45afd60](https://github.com/dak2/rblean/commit/45afd60a125d5b6e1c30deaeab9f6d2d84fd32f1))
* keep servers open until the process ends ([#105](https://github.com/dak2/rblean/issues/105)) ([8858ea2](https://github.com/dak2/rblean/commit/8858ea2b116e0c09304db75b211adeebb82ca4e7))
* leave the backtrace out of a panic's TermError ([#109](https://github.com/dak2/rblean/issues/109)) ([7e16bc3](https://github.com/dak2/rblean/commit/7e16bc3773db8cee883d8fef3e5a1be83c938cad))
* point a panic's TermError at the line in the source ([#110](https://github.com/dak2/rblean/issues/110)) ([65d7445](https://github.com/dak2/rblean/commit/65d74456a9c214fb13dac2b4d70dd204807b2c62))

## [0.9.0](https://github.com/dak2/rblean/compare/v0.8.0...v0.9.0) (2026-12-20)


### Features

* find a counterexample to a Lean property in Ruby code ([#99](https://github.com/dak2/rblean/issues/99)) ([87219c4](https://github.com/dak2/rblean/commit/87219c473d59148d956a855d0119d2b8fab9705c))
* shrink counterexamples ([#102](https://github.com/dak2/rblean/issues/102)) ([d4f4e0f](https://github.com/dak2/rblean/commit/d4f4e0fee6d8c29d6cff35d85192e0ef0ae2b9cd))


### Bug Fixes

* accept imports in declaration_axioms ([#104](https://github.com/dak2/rblean/issues/104)) ([125cbd5](https://github.com/dak2/rblean/commit/125cbd5bc7ceda802fbcbc31305bd3465715b911))
* generate values of types with instance arguments ([#103](https://github.com/dak2/rblean/issues/103)) ([8632ee2](https://github.com/dak2/rblean/commit/8632ee219d0c29ee0648ec7367282c685c285702))
* name the proof field when bind cannot derive a type's JSON ([#100](https://github.com/dak2/rblean/issues/100)) ([4003b35](https://github.com/dak2/rblean/commit/4003b35fc6211ea5a428137f32f7bc6616ce2fe6))

## [0.8.0](https://github.com/dak2/rblean/compare/v0.7.2...v0.8.0) (2026-12-13)


### ⚠ BREAKING CHANGES

* a type that derives ToJson and FromJson itself passes as JSON, not as a Data class.

### Features

* pass types with their own ToJson and FromJson as their JSON ([#98](https://github.com/dak2/rblean/issues/98)) ([ccfa78d](https://github.com/dak2/rblean/commit/ccfa78dc9b1186abbd457d2f6f07147ddc860b37))
* print bound values with their Lean constructor names ([#96](https://github.com/dak2/rblean/issues/96)) ([30b9a28](https://github.com/dak2/rblean/commit/30b9a28c546d8f871e8f5a40cafe0fb214129101))

## [0.7.2](https://github.com/dak2/rblean/compare/v0.7.1...v0.7.2) (2026-12-12)


### Bug Fixes

* eval Float and spot sorry in examples on older Lean ([#94](https://github.com/dak2/rblean/issues/94)) ([a38c19c](https://github.com/dak2/rblean/commit/a38c19cd680d5e2e0bec45ddeb4192b032394cf9))

## [0.7.1](https://github.com/dak2/rblean/compare/v0.7.0...v0.7.1) (2026-12-11)


### Bug Fixes

* bind on Lean versions without Expr.containsMVar ([#91](https://github.com/dak2/rblean/issues/91)) ([ac3fda0](https://github.com/dak2/rblean/commit/ac3fda08fbb204d530f2249b074873585b60cc7f))

## [0.7.0](https://github.com/dak2/rblean/compare/v0.6.0...v0.7.0) (2026-12-11)


### Features

* start a new lean on the call after lean --server dies ([#86](https://github.com/dak2/rblean/issues/86)) ([8bd40fc](https://github.com/dak2/rblean/commit/8bd40fcb48e89cc1b64336a0bd911b9dd2225065))


### Bug Fixes

* name the implicit argument a bound function's type depends on ([#85](https://github.com/dak2/rblean/issues/85)) ([aa972b7](https://github.com/dak2/rblean/commit/aa972b73b4321fde551054f547438e9bfc13bd4b))
* reject functions with an implicit argument Lean cannot infer at bind ([#82](https://github.com/dak2/rblean/issues/82)) ([9f5bad5](https://github.com/dak2/rblean/commit/9f5bad50b4e990d912c7fe2e081608c124a54191))

## [0.6.0](https://github.com/dak2/rblean/compare/v0.5.0...v0.6.0) (2026-12-09)


### Features

* bind inductives and structures with type parameters ([#79](https://github.com/dak2/rblean/issues/79)) ([cec8bdf](https://github.com/dak2/rblean/commit/cec8bdf3cce391c38a7e29c9844b5834b753051d))


### Bug Fixes

* free bind's state for sources no longer bound ([#78](https://github.com/dak2/rblean/issues/78)) ([2c72590](https://github.com/dak2/rblean/commit/2c72590f4d58cd1534d5ce150e2b3371db358301))

## [0.5.0](https://github.com/dak2/rblean/compare/v0.4.1...v0.5.0) (2026-12-08)


### ⚠ BREAKING CHANGES

* hide Server#protocol ([#77](https://github.com/dak2/rblean/issues/77))

### Bug Fixes

* name the called method in timeouts of eval, bind and axioms ([#75](https://github.com/dak2/rblean/issues/75)) ([ab38c4f](https://github.com/dak2/rblean/commit/ab38c4f1b3a8fcff0253788e35e9a22f6258aed4))


### Code Refactoring

* hide Server#protocol ([#77](https://github.com/dak2/rblean/issues/77)) ([48e3c3a](https://github.com/dak2/rblean/commit/48e3c3ab2f6d8a7d2ae9e4bb73f537f558b1d82f))

## [0.4.1](https://github.com/dak2/rblean/compare/v0.4.0...v0.4.1) (2026-12-07)


### Bug Fixes

* raise SourceError when the eval source fails where the term depends on it ([#72](https://github.com/dak2/rblean/issues/72)) ([7fcb311](https://github.com/dak2/rblean/commit/7fcb3112a34cbbe36546bab5d1909ad962634512))

## [0.4.0](https://github.com/dak2/rblean/compare/v0.3.1...v0.4.0) (2026-12-06)


### ⚠ BREAKING CHANGES

* raise TermError when Lean rejects the term in eval, bind and axioms ([#68](https://github.com/dak2/rblean/issues/68))

### Features

* raise TermError when Lean rejects the term in eval, bind and axioms ([#68](https://github.com/dak2/rblean/issues/68)) ([da5839b](https://github.com/dak2/rblean/commit/da5839b5608e25c9b21d2a3c86703fbf5d95fb43))

## [0.3.1](https://github.com/dak2/rblean/compare/v0.3.0...v0.3.1) (2026-12-06)


### Bug Fixes

* keep Float exact in types the eval source derives ToJson for ([#63](https://github.com/dak2/rblean/issues/63)) ([bea6bbd](https://github.com/dak2/rblean/commit/bea6bbd9f3d1f58d8da3e1e38dd4d858fad0bf22))
* raise SourceError when the eval source stops Lean before the #eval ([#64](https://github.com/dak2/rblean/issues/64)) ([6503f9f](https://github.com/dak2/rblean/commit/6503f9fbd7f46c9781c7045dbcc5c1fbcfb0e02c))

## [0.3.0](https://github.com/dak2/rblean/compare/v0.2.1...v0.3.0) (2026-12-06)


### Features

* take and return tuples of bind as flat arrays ([#60](https://github.com/dak2/rblean/issues/60)) ([4bcef35](https://github.com/dak2/rblean/commit/4bcef35d4f3e48097ffb8365d2d53727d13ef356))


### Bug Fixes

* list axioms under strict mode ([#57](https://github.com/dak2/rblean/issues/57)) ([b2e1c18](https://github.com/dak2/rblean/commit/b2e1c18a4bf111170fd40422fd72411974de8948))
* pass Float through eval and bind without rounding ([#62](https://github.com/dak2/rblean/issues/62)) ([8a13bde](https://github.com/dak2/rblean/commit/8a13bde935b3142e901b3c6c459453450bcc7c86))
* pass values nested up to 500 levels through eval and bind ([#59](https://github.com/dak2/rblean/issues/59)) ([a093837](https://github.com/dak2/rblean/commit/a093837da3e02703699f31be5314e11290b1156a))

## [0.2.1](https://github.com/dak2/rblean/compare/v0.2.0...v0.2.1) (2026-12-05)


### Bug Fixes

* drop RBLEAN_DEBUG and the logger dependency ([#56](https://github.com/dak2/rblean/issues/56)) ([8e62ec5](https://github.com/dak2/rblean/commit/8e62ec59831715c46fbe09966df438e1edf37988))
* list axioms of a file under its own module in the CLI ([#54](https://github.com/dak2/rblean/issues/54)) ([6edbe7d](https://github.com/dak2/rblean/commit/6edbe7db4787e3f6a083b38e3b07a85db357819b))
* report sorry in an example from declaration_axioms ([#53](https://github.com/dak2/rblean/issues/53)) ([a27e51b](https://github.com/dak2/rblean/commit/a27e51b6b3f4bca4655add489040ea444f2a8e67))

## [0.2.0](https://github.com/dak2/rblean/compare/v0.1.0...v0.2.0) (2026-12-05)


### ⚠ BREAKING CHANGES

* rename RbLean.open to RbLean.start ([#51](https://github.com/dak2/rblean/issues/51))

### Features

* list the axioms of every declaration in a source ([#47](https://github.com/dak2/rblean/issues/47)) ([df21845](https://github.com/dak2/rblean/commit/df21845afe9f4d1987d462461d8015a1db1a2003))
* rename RbLean.open to RbLean.start ([#51](https://github.com/dak2/rblean/issues/51)) ([c63edd2](https://github.com/dak2/rblean/commit/c63edd2358b97a27514af84d7606ad1b2cbe3193))

## [0.1.0](https://github.com/dak2/rblean/compare/v0.0.3...v0.1.0) (2026-12-05)


### Features

* call a Lean function from Ruby ([#40](https://github.com/dak2/rblean/issues/40)) ([2dd5202](https://github.com/dak2/rblean/commit/2dd5202c5e12bdf7d033a3f4c750429b6e00abca))
* map Lean structures and inductives to Ruby classes ([#42](https://github.com/dak2/rblean/issues/42)) ([6644e57](https://github.com/dak2/rblean/commit/6644e57d972a8f8d51b6097433ab46b001ced6dc))


### Bug Fixes

* keep a one-shot elaborate from hanging, leaving lean behind or crashing on odd output ([#44](https://github.com/dak2/rblean/issues/44)) ([83b9499](https://github.com/dak2/rblean/commit/83b94991f842021997333d4c72af07a901f5bf25))
* raise on a panic in eval instead of a JSON parse error ([#39](https://github.com/dak2/rblean/issues/39)) ([a364c17](https://github.com/dak2/rblean/commit/a364c179a73412f60e430f2df75a60be16052747))

## [0.0.3](https://github.com/dak2/rblean/compare/v0.0.2...v0.0.3) (2026-12-04)


### Features

* evaluate a term and return it as a Ruby value ([#33](https://github.com/dak2/rblean/issues/33)) ([e37f3af](https://github.com/dak2/rblean/commit/e37f3af3d9418f4d3a1c1ef363d78fc0bfbdc75b))

## [0.0.2](https://github.com/dak2/rblean/compare/v0.0.1...v0.0.2) (2026-12-04)


### Miscellaneous Chores

* release 0.0.2 ([#30](https://github.com/dak2/rblean/issues/30)) ([26d1beb](https://github.com/dak2/rblean/commit/26d1bebb411310e615970cc6324210454c799142))
