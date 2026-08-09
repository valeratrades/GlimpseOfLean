{
  inputs = {
    v_flakes.url = "github:valeratrades/v_flakes?ref=v1.6";
    lean4-nix.url = "github:lenianiva/lean4-nix/ecaa70749083e6a0e6e0814c6a66b7561754b6db"; # 2026-01-10
    lean4-nix.inputs.nixpkgs.follows = "v_flakes/nixpkgs";
    lean4-nix.inputs.flake-parts.follows = "v_flakes/flake-parts";
  };

  outputs = inputs @ {
    v_flakes,
    lean4-nix,
    ...
  }:
    v_flakes.flake-parts.lib.mkFlake {inherit inputs;} {
      systems = [
        "aarch64-darwin"
        "aarch64-linux"
        "x86_64-darwin"
        "x86_64-linux"
      ];

      perSystem = {
        system,
        pkgs,
        ...
      }: let
        github = v_flakes.github {
          inherit pkgs;
          syncFork = true;
        };
      in {
        _module.args.pkgs = import v_flakes.default_nixpkgs {
          inherit system;
          overlays = [(lean4-nix.readToolchainFile ./lean-toolchain)];
        };

        packages.default =
          ((lean4-nix.lake {inherit pkgs;}).mkPackage {
            src = ./.;
            roots = ["GlimpseOfLean"];
          })
          .executable;

        devShells.default = pkgs.mkShell {
          packages = with pkgs.lean; [lean-all];
          # not `utils.combine`: that mandates a rust toolchain, and this repo has none
          shellHook = v_flakes.utils.unwrapShellHook github.shellHook;
        };
      };
    };
}
