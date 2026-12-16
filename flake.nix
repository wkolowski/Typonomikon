{
  description = "Typonomikon";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-26.11";

  outputs = { self, nixpkgs }:
    let
      system = "x86_64-linux";
      pkgs = nixpkgs.legacyPackages.${system};
    in
    {
      packages.${system} = import ./default.nix { inherit pkgs; };

      devShells.${system} = import ./shell.nix { inherit pkgs; };
    };
}
